//! Versioned probe metadata followed by a bounded syntax-only DAG.
use super::*;
use felix_core::{checked_foundation, CoreType, FoundationAxiomTag};
use felix_kernel::certificate::diagnostic::{self, Input};
use felix_solver::{SolverBudget, Tier2Config};

const MAGIC: &[u8] = b"FLXNAT01";
const NAME_LIMIT: usize = 65536;

/// One policy for both producers and consumers of standalone native files.
/// This does not change what budgets the verifier may use for a real proof.
pub(super) fn validate_policy(cfg: &SolverConfig) -> Result<(), String> {
    let (budget, tier) = (cfg.budget, cfg.tier2);
    if budget.max_work > 32 << 20
        || budget.max_clauses > 1 << 20
        || budget.max_proof_nodes > 1 << 20
        || tier.work_multiplier > 1024
        || tier.clause_multiplier > 1024
        || tier.proof_node_multiplier > 1024
    {
        return Err("native resource limit".into());
    }
    if tier.enabled
        && (budget.max_work.saturating_mul(tier.work_multiplier) > 128 << 20
            || budget.max_clauses.saturating_mul(tier.clause_multiplier) > 4 << 20
            || budget
                .max_proof_nodes
                .saturating_mul(tier.proof_node_multiplier)
                > 4 << 20)
    {
        return Err("native tier-2 resource limit".into());
    }
    Ok(())
}

fn put(data: &mut Vec<u8>, n: usize) {
    data.extend_from_slice(&(n as u64).to_le_bytes());
}
fn text(data: &mut Vec<u8>, s: &str) -> Result<(), String> {
    if s.len() > NAME_LIMIT || data.len() + s.len() + 8 > FILE_LIMIT as usize {
        return Err("native text too long".into());
    }
    put(data, s.len());
    data.extend_from_slice(s.as_bytes());
    Ok(())
}

pub(crate) fn encode(
    marker: &str,
    location: &str,
    p: &SolverProblem<'_, GlobalId>,
    direct_count: usize,
    prefix: &[FrozenCheckedCore<GlobalId>],
    cfg: &SolverConfig,
    reason: &str,
) -> Result<Vec<u8>, String> {
    validate_policy(cfg)?;
    if p.import_base != prefix.len()
        || direct_count > p.premises.len()
        || prefix.len().saturating_add(p.premises.len()) > LIMITS.maximum_list_elements as usize
    {
        return Err("native premise table size".into());
    }
    let mut data = MAGIC.to_vec();
    for s in [marker, location, reason] {
        text(&mut data, s)?;
    }
    data.push(match p.task_mode {
        SolverTaskMode::Theorem => 0,
        SolverTaskMode::Contradiction => 1,
    });
    data.extend(
        [
            cfg.enabled,
            cfg.enable_direct,
            cfg.enable_congruence,
            cfg.enable_prop_inst,
            cfg.enable_superposition,
            cfg.tier2.enabled,
        ]
        .map(u8::from),
    );
    for n in [
        cfg.budget.max_work,
        cfg.budget.max_clauses,
        cfg.budget.max_proof_nodes,
        cfg.tier2.work_multiplier,
        cfg.tier2.clause_multiplier,
        cfg.tier2.proof_node_multiplier,
        p.import_base,
        direct_count,
        p.premises.len(),
    ] {
        put(&mut data, n);
    }
    let mut imports = prefix.to_vec();
    for premise in p.premises {
        text(&mut data, premise.name)?;
        match premise.source {
            PremiseSource::Imported => data.push(0),
            PremiseSource::Foundation(tag) => data.extend([1, tag.code()]),
        }
        imports.push(premise.fact.clone());
    }
    let input = Input {
        context: p.ctx.types().clone(),
        goal: p.goal.clone(),
        hypotheses: p.ctx.hypotheses().to_vec(),
        imports,
    };
    let dag = diagnostic::encode(&input, |g| Some(g.0.to_le_bytes().to_vec()), LIMITS)
        .map_err(|e| e.to_string())?;
    if data.len() + dag.len() > FILE_LIMIT as usize {
        return Err("native specimen too large".into());
    }
    data.extend_from_slice(&dag);
    Ok(data)
}

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (first, rest) = self
            .0
            .split_at_checked(n)
            .ok_or("truncated native specimen")?;
        self.0 = rest;
        Ok(first)
    }
    fn byte(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }
    fn flag(&mut self) -> Result<bool, String> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("invalid native flag".into()),
        }
    }
    fn number(&mut self, limit: usize) -> Result<usize, String> {
        let value = u64::from_le_bytes(self.take(8)?.try_into().map_err(|_| "truncated integer")?);
        let n = usize::try_from(value).map_err(|_| "native integer overflow")?;
        if n > limit {
            return Err("native resource limit".into());
        }
        Ok(n)
    }
    fn text(&mut self) -> Result<String, String> {
        let n = self.number(NAME_LIMIT)?;
        std::str::from_utf8(self.take(n)?)
            .map(str::to_owned)
            .map_err(|e| e.to_string())
    }
    fn policy(&mut self) -> Result<SolverConfig, String> {
        let enabled = self.flag()?;
        let enable_direct = self.flag()?;
        let enable_congruence = self.flag()?;
        let enable_prop_inst = self.flag()?;
        let enable_superposition = self.flag()?;
        let tier2 = self.flag()?;
        let budget = SolverBudget {
            max_work: self.number(usize::MAX)?,
            max_clauses: self.number(usize::MAX)?,
            max_proof_nodes: self.number(usize::MAX)?,
        };
        let tier2 = Tier2Config {
            enabled: tier2,
            work_multiplier: self.number(usize::MAX)?,
            clause_multiplier: self.number(usize::MAX)?,
            proof_node_multiplier: self.number(usize::MAX)?,
        };
        let policy = SolverConfig {
            enabled,
            budget,
            tier2,
            enable_direct,
            enable_congruence,
            enable_prop_inst,
            enable_superposition,
        };
        validate_policy(&policy)?;
        Ok(policy)
    }
}

pub(super) fn decode(data: &[u8]) -> Result<NativeProbe, String> {
    let mut r = Reader(data);
    if data.len() > FILE_LIMIT as usize || r.take(MAGIC.len())? != MAGIC {
        return Err("invalid native specimen".into());
    }
    let marker = r.text()?;
    let location = r.text()?;
    let reason = r.text()?;
    let mode = if r.flag()? {
        SolverTaskMode::Contradiction
    } else {
        SolverTaskMode::Theorem
    };
    let policy = r.policy()?;
    let max = LIMITS.maximum_list_elements as usize;
    let base = r.number(max)?;
    let direct_count = r.number(max)?;
    let count = r.number(max - base)?;
    if direct_count > count {
        return Err("direct premise count".into());
    }
    let mut metadata = Vec::new();
    for _ in 0..count {
        let name = r.text()?;
        let source = if r.flag()? {
            PremiseSource::Foundation(
                FoundationAxiomTag::from_code(r.byte()?).map_err(|_| "unknown foundation axiom")?,
            )
        } else {
            PremiseSource::Imported
        };
        metadata.push((name, source));
    }
    let (mut inputs, typing) = diagnostic::decode(
        r.0,
        |bytes| Some(GlobalId(u64::from_le_bytes(bytes.try_into().ok()?))),
        LIMITS,
    )
    .map_err(|e| e.to_string())?;
    if inputs.imports.len() != base + count
        || inputs.goal.context() != &inputs.context
        || inputs.goal.core_type() != &CoreType::Prop
        || inputs
            .hypotheses
            .iter()
            .any(|h| h.context() != &inputs.context || h.core_type() != &CoreType::Prop)
    {
        return Err("inconsistent native environment".into());
    }
    let foundation = checked_foundation().map_err(|e| format!("foundation: {e:?}"))?;
    let mut premises = Vec::new();
    for ((name, source), fact) in metadata.into_iter().zip(inputs.imports.drain(base..)) {
        if let PremiseSource::Foundation(tag) = source {
            if fact != foundation.axiom_frozen(tag).eliminate_void::<GlobalId>() {
                return Err("native foundation mismatch".into());
            }
        }
        premises.push(Premise { name, source, fact });
    }
    Ok(NativeProbe {
        marker,
        location,
        reason,
        policy,
        direct_count,
        ctx: ProofContext::scoped(foundation, typing, inputs.context, inputs.hypotheses),
        goal: inputs.goal,
        prefix: inputs.imports,
        premises,
        mode,
    })
}
