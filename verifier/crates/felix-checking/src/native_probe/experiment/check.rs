//! Independent, read-only replay of a training record. The supplied
//! certificate describes a candidate, never its own authorization context.
use super::*;
use felix_kernel::certificate;

pub const MAX_SPECIMEN_BYTES: u64 = FILE_LIMIT;
pub const MAX_PROOF_BYTES: u64 = LIMITS.maximum_input_bytes;
pub const MAX_SLOTS: u64 = LIMITS.maximum_list_elements;

/// Recomputed from the replayed certificate, not from the producer's report.
#[derive(Debug)]
pub struct ReplayedDependencies {
    pub dependencies: ProofDependencies,
    pub premise_dependencies: Vec<usize>,
}

/// Check one recorded proof against its original serialized problem and
/// ordered selection. Both slot lists are in original specimen coordinates.
/// Returns dependency metadata only. No solver, verifier cache or module
/// environment is consulted or modified.
pub fn check(
    data: &[u8],
    slots: &[usize],
    used_premises: &[usize],
    proof: &[u8],
) -> Result<ReplayedDependencies, String> {
    if proof.len() > MAX_PROOF_BYTES as usize || used_premises.len() > slots.len() {
        return Err("oversized experiment proof or import table".into());
    }
    let input = codec::decode(data)?;
    let view = View::select(&input, slots)?;
    let problem = input.problem(&view.premises);
    let assigned = used_premises
        .iter()
        .map(|&original| {
            view.positions
                .get(original)
                .copied()
                .flatten()
                .ok_or("proof import outside the selected premises")
        })
        .collect::<Result<Vec<_>, _>>()?;
    // This checks prefix size, source kind and slot uniqueness, including
    // assigned imports that turn out to be absent from the final DAG.
    let imports = crate::certificates::current_imports(&problem, &input.prefix, &assigned)
        .ok_or("invalid experiment import table")?;
    let ctx = problem.ctx;
    let candidates = certificate::decode(
        proof,
        ctx.global_typing(),
        |bytes| Some(GlobalId(u64::from_le_bytes(bytes.try_into().ok()?))),
        LIMITS,
    )
    .map_err(|e| e.to_string())?;
    let [candidate] = candidates.as_slice() else {
        return Err("expected exactly one experiment proof".into());
    };
    let usage = candidate
        .inspect_dependencies()
        .map_err(|e| e.to_string())?;
    crate::certificates::admission::validate_dependencies(
        &usage,
        problem.import_base,
        imports.len(),
        problem.premises.iter().map(|p| p.source),
    )?;
    candidate
        .replay(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            problem.goal,
        )
        .map_err(|e| format!("kernel replay failed: {e}"))?;
    let premise_dependencies = original_dependencies(&problem, slots, used_premises, &usage)?;
    Ok(ReplayedDependencies {
        dependencies: usage,
        premise_dependencies,
    })
}
