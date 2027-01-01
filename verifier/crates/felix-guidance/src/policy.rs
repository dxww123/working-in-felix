//! Convert model outputs to positional ranks and caps. No clocks are read
//! at inference time. WallTimeSmith uses relative engine costs.
use crate::{
    json::Value,
    network::{Estimate, Prediction},
};
use felix_solver::guidance::Allocation;
use std::{fmt, str::FromStr};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    AdaptiveBudget,
    ExpectedCost,
    WallTimeSmith,
}

impl fmt::Display for Mode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::AdaptiveBudget => "adaptive-budget",
            Self::ExpectedCost => "expected-cost",
            Self::WallTimeSmith => "wall-time-smith",
        })
    }
}

impl FromStr for Mode {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, String> {
        match s {
            "adaptive_budget" | "adaptive-budget" => Ok(Self::AdaptiveBudget),
            "expected_cost" | "expected-cost" => Ok(Self::ExpectedCost),
            "wall_time_smith" | "wall-time-smith" => Ok(Self::WallTimeSmith),
            _ => Err(format!("unknown model policy {s}")),
        }
    }
}

// Portable scheduling defaults. The first column is a unitless weight, with
// direct lookup as the baseline. The remaining columns bound the cost of a
// failed pass as a fraction of its cap and set the confidence cutoff.
struct Profile {
    relative_cost: f64,
    failure: f64,
    skip: f64,
}
impl Profile {
    fn for_engine(name: &str) -> Option<Self> {
        let (relative_cost, failure, skip) = match name {
            "direct" => (1., 0.02, 0.05),
            "congruence" => (2., 0.08, 0.08),
            "prop_inst" => (4., 0.60, 0.22),
            "superposition" => (16., 0.85, 0.05),
            "ho_reduce" => (12., 0.99, 0.05),
            "goal_split" => (10., 0.98, 0.05),
            _ => return None,
        };
        Some(Self {
            relative_cost,
            failure,
            skip,
        })
    }

    fn work(&self, e: Estimate) -> f64 {
        let cap = e.cap as f64;
        let fail = e.cost.max(self.failure * cap).min(cap + 1.);
        e.probability * e.cost + (1. - e.probability) * fail
    }

    fn smith(&self, e: Estimate) -> f64 {
        e.probability / (self.relative_cost * self.work(e)).max(10.)
    }

    fn timed_pass(&self, p: &Prediction, backup: bool, can_probe: bool) -> Candidate {
        let full = p.full;
        if !backup && full.probability < self.skip {
            return Candidate::skip(full.probability);
        }
        let score = self.smith(full);
        if can_probe && p.name == "prop_inst" && p.small.probability >= 0.18 {
            let probe = self.smith(p.small);
            if probe >= 0.90 * score {
                return Candidate {
                    score: probe,
                    work: p.small.cap,
                };
            }
        }
        Candidate {
            score,
            work: full.cap,
        }
    }
}

struct Candidate {
    score: f64,
    work: usize,
}

impl Candidate {
    fn skip(probability: f64) -> Self {
        Self {
            score: -1e9 + probability,
            work: 0,
        }
    }
}

/// Convert model estimates into allocations for the available strategies.
#[derive(Debug)]
pub struct Policy {
    pub mode: Mode,
    pub fail_penalty: f64,
    pub cost_weight: f64,
    pub min_top: f64,
    pub skip: f64,
    pub uncertain: f64,
    pub probe_min: f64,
    pub probe_ratio: f64,
    pub keep_backup: bool,
}

impl Policy {
    pub(crate) fn load(v: &Value, override_mode: Option<Mode>) -> Result<Self, String> {
        let read = |key: &str, max: f64| -> Result<f64, String> {
            let x = v.get(key)?.number()?;
            (0.0..=max)
                .contains(&x)
                .then_some(x)
                .ok_or_else(|| format!("invalid policy field {key}"))
        };
        let default = v.text("mode")?.parse()?;
        let Value::Boolean(keep_backup) = v.get("keep_best_full_backup")? else {
            return Err("invalid keep_best_full_backup".into());
        };
        Ok(Self {
            mode: override_mode.unwrap_or(default),
            fail_penalty: read("fail_penalty", f64::MAX)?,
            cost_weight: read("cost_weight", f64::MAX)?,
            min_top: read("p_min_top1", 1.)?,
            skip: read("p_skip", 1.)?,
            uncertain: read("uncertain_sup_p_hi", 1.)?,
            probe_min: read("fast_probe_min_p512", 1.)?,
            probe_ratio: read("fast_probe_cost_ratio", f64::MAX)?,
            keep_backup: *keep_backup,
        })
    }

    // Decide eligibility before ranking. Promoting a short probe and later
    // restoring its full budget can consume the entire guided slice.
    fn can_probe(&self, p: &Prediction, backup: bool) -> bool {
        p.small.cap < p.full.cap && !(backup && self.keep_backup)
    }

    /// Allocate work in offer order for the full and short estimates of each pass.
    pub fn plan(&self, predictions: &[Prediction]) -> Option<Vec<Allocation>> {
        if predictions.iter().any(|p| {
            p.small.cap == 0
                || p.small.cap > p.full.cap
                || [p.full, p.small].iter().any(|e| {
                    !(0.0..=1.0).contains(&e.probability) || !e.cost.is_finite() || e.cost < 0.
                })
        }) {
            return None;
        }
        let backup = best(predictions.iter().map(|p| p.full.probability))?;
        let viable = predictions
            .iter()
            .any(|p| p.full.probability >= self.min_top);
        // Abstain cleanly when no offered pass reaches the minimum confidence
        // threshold so hard obligations keep 100% of their default solver budget.
        if !viable {
            return None;
        }
        let mut candidates = Vec::with_capacity(predictions.len());
        for (i, p) in predictions.iter().enumerate() {
            let profile = Profile::for_engine(p.name)?;
            let candidate = if self.mode == Mode::WallTimeSmith {
                profile.timed_pass(p, i == backup, self.can_probe(p, i == backup))
            } else {
                let mut cost = self.cost_weight * profile.work(p.full)
                    + (1. - p.full.probability) * self.fail_penalty;
                if p.full.probability < self.min_top {
                    cost += 1e6;
                }
                Candidate {
                    score: -cost,
                    work: p.full.cap,
                }
            };
            if !candidate.score.is_finite() {
                return None;
            }
            candidates.push(candidate);
        }
        if self.mode == Mode::AdaptiveBudget {
            self.adapt(predictions, &mut candidates, backup)?;
        }
        // Dense ranks preserve ties and let the solver break them in offer order.
        let mut distinct: Vec<_> = candidates.iter().map(|c| c.score).collect();
        distinct.sort_by(f64::total_cmp);
        distinct.dedup();
        Some(
            candidates
                .into_iter()
                .map(|c| Allocation {
                    score: distinct.partition_point(|&s| s < c.score) as i32,
                    work: c.work,
                })
                .collect(),
        )
    }

    fn adapt(
        &self,
        predictions: &[Prediction],
        candidates: &mut [Candidate],
        backup: usize,
    ) -> Option<()> {
        let top = best(candidates.iter().map(|c| c.score))?;
        let first = &predictions[top];
        if top != backup
            && first.small.cap < first.full.cap
            && first.full.probability < self.uncertain
            && predictions[backup].full.probability >= first.full.probability + 0.03
            && first.small.probability >= 0.25
        {
            candidates[top].work = first.small.cap;
        }
        let mut gain = 0.;
        let mut probe = None;
        for (i, p) in predictions.iter().enumerate() {
            if i == top {
                continue;
            }
            if i != backup && p.full.probability < self.skip {
                candidates[i] = Candidate::skip(p.full.probability);
                continue;
            }
            if !self.can_probe(p, i == backup) {
                continue;
            }
            let e = p.small;
            if e.probability >= self.probe_min && e.cost <= first.full.cost * self.probe_ratio {
                let fail = (e.cap as f64 + 1.).min(e.cost.max(420.));
                let saving =
                    e.probability * (first.full.cost - e.cost) - (1. - e.probability) * fail;
                if saving > gain {
                    gain = saving;
                    probe = Some(i);
                }
            }
        }
        if let Some(i) = probe {
            candidates[i] = Candidate {
                score: candidates[top].score + 100.,
                work: predictions[i].small.cap,
            };
        }
        Some(())
    }
}

fn best(scores: impl Iterator<Item = f64>) -> Option<usize> {
    scores
        .enumerate()
        .max_by(|(i, a), (j, b)| a.total_cmp(b).then(j.cmp(i)))
        .map(|(i, _)| i)
}
