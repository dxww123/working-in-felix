//! Reuse conjunction projections shared by multiple input clauses.

use super::skolem::SkolemState;
use crate::engines::superposition::cnf::{CnfStep, InputSource};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_kernel::{BuiltProof, ProofContext};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum SpineSource {
    Premise(usize),
    Hyp(usize),
}

pub(super) type HoistedSpines = BTreeMap<SpineSource, BTreeMap<Vec<bool>, usize>>;

pub(super) fn spine_source_of(src: InputSource) -> Option<SpineSource> {
    match src {
        InputSource::Premise(ix) => Some(SpineSource::Premise(ix)),
        InputSource::Hyp(ix) => Some(SpineSource::Hyp(ix)),
        _ => None,
    }
}

pub(super) fn extract_and_spine(mut step: &CnfStep) -> (Option<u32>, Vec<bool>, &CnfStep) {
    let mut norm_target = None;
    if let CnfStep::BetaEtaConvert { target_id, inner } = step {
        norm_target = Some(*target_id);
        step = inner;
    }
    let mut path = Vec::new();
    loop {
        match step {
            CnfStep::AndRefuteLeft(inner) => {
                path.push(false);
                step = inner;
            }
            CnfStep::AndRefuteRight(inner) => {
                path.push(true);
                step = inner;
            }
            _ => return (norm_target, path, step),
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_input_spine_start<'a, G: Clone + Ord>(
    ctx: &ProofContext<G>,
    src: SpineSource,
    step: &'a CnfStep,
    state: &SkolemState<G>,
    extra_hyps: usize,
    hoisted_spines: &HoistedSpines,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, &'a CnfStep, usize), ReconstructError> {
    if let Some(src_map) = hoisted_spines.get(&src) {
        let (_, path, rest) = extract_and_spine(step);
        for k in (1..=path.len()).rev() {
            if let Some(&lvl) = src_map.get(&path[..k]) {
                let mut pf =
                    rec.use_hypothesis_in(ctx, state.hyp_ix_from_level(lvl, extra_hyps))?;
                for &go_right in &path[k..] {
                    pf = if go_right {
                        rec.prove_and_right(pf)?
                    } else {
                        rec.prove_and_left(pf)?
                    };
                }
                return Ok((pf, rest, 1 + (path.len() - k)));
            }
        }
    }
    let pf = match src {
        SpineSource::Premise(ix) => rec.use_premise_in(ctx, ix)?,
        SpineSource::Hyp(ix) => rec.use_hypothesis_in(ctx, state.ref_ctx_hyp_ix(ix, extra_hyps))?,
    };
    Ok((pf, step, 1))
}
