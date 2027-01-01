//! Obvious candidates are untrusted. Every call site reconstructs its source
//! policy, citations, definition closure, context and goal before this lookup.
//! No failed search is a certificate. A miss runs ordinary search unchanged.
use super::{Writer, CURRENT, LIMITS, MAX_BYTES};
use crate::obvious::{
    driver::run_with_trace, observations::RuleTrace, ObviousBudget, ObviousLimits,
    ObviousRunReport, ProofRequirement, SearchPolicy, SearchRequest as ObviousRequest,
};
use crate::{CheckingError, GlobalId};
use felix_core::{FrozenCheckedCore, ScopedCheckedCore};
use felix_kernel::{certificate, BuiltProof, HypothesisIx, ImportIx, ProofContext};
use std::borrow::Cow;
use std::collections::BTreeSet;

type Fact = FrozenCheckedCore<GlobalId>;
type Proof = BuiltProof<GlobalId>;

#[cfg(test)]
mod tests;

/// Outside the size range of an ordinary generated DAG frame.
const TAG: &[u8] = b"\xff\xff\xff\xffOBV1";
const SOLVER: &[u8] = b"\xff\xff\xff\xffSLV1";
const ALTERNATIVE: &[u8] = b"\xff\xff\xff\xffALT1";
const MAX_SLOTS: usize = LIMITS.maximum_list_elements as usize;
const MAX_FRAME: usize = LIMITS.maximum_input_bytes as usize;

/// This marker only selects which candidate to try first. A missing,
/// misplaced or damaged proof must still fall through to ordinary search.
pub(crate) fn try_solver_first() -> bool {
    CURRENT.with_borrow_mut(|slot| {
        let Some(writer) = slot.as_mut() else {
            return false;
        };
        writer.flush();
        writer.failed.is_none()
            && writer.matching
            && writer
                .bytes
                .get(writer.verified..)
                .is_some_and(|b| b.starts_with(SOLVER))
    })
}

pub(crate) fn record_solver_route() {
    record_route(SOLVER, &[]);
}

pub(crate) fn record_alternative(kind: Kind) {
    record_route(ALTERNATIVE, &[kind as u8]);
}

fn record_route(tag: &[u8], payload: &[u8]) {
    CURRENT.with_borrow_mut(|slot| {
        if let Some(writer) = slot {
            writer.flush();
            if writer.failed.is_none() {
                if tag.len() + payload.len() > MAX_BYTES.saturating_sub(writer.verified) {
                    writer.failed = Some("module proof archive exceeds 256 MiB".into());
                    return;
                }
                writer.append(tag);
                writer.append(payload);
            }
        }
    });
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub(crate) enum Kind {
    Implicit = 1,
    Definition = 2,
    Cited = 3,
    AutoLocal = 4,
    AutoStructure = 5,
    // 6 was the search hint for equality transport, now a direct proof.
    ByCase = 7,
    ReplacePred = 8,
    Inductive = 9,
    // 10 was the search hint for definition results, now a direct proof.
    AliasTransport = 11,
}

/// A route hint can suggest trying the other source rules and available
/// subproofs. A miss on any branch must leave ordinary search intact.
pub(crate) fn try_alternative<T>(
    kind: Kind,
    f: impl FnOnce() -> Result<T, CheckingError>,
) -> Result<Option<T>, CheckingError> {
    let Some(trial) = CURRENT.with_borrow_mut(|slot| {
        let writer = slot.as_mut()?;
        if !writer.matching {
            return None;
        }
        writer.flush();
        if writer.failed.is_some() || !writer.matching {
            return None;
        }
        let tail = writer.bytes.get(writer.verified..)?;
        if tail.strip_prefix(ALTERNATIVE)?.first() != Some(&(kind as u8)) {
            return None;
        }
        let mut trial = writer.clone();
        trial.verified += ALTERNATIVE.len() + 1;
        Some(trial)
    }) else {
        return Ok(None);
    };
    // Only a source rule can enter a smaller child obligation. Each trial
    // consumes exactly one hint and restores its parent's no-search policy.
    let mut trial = trial;
    let parent_probing = std::mem::replace(&mut trial.probing, true);
    let mut restore = super::Restore(CURRENT.replace(Some(trial)));
    let result = match f() {
        Ok(value) => value,
        Err(CheckingError::ModuleArtifact(_)) => return Ok(None),
        // In particular, a failed kernel admission is never a route miss.
        Err(error) => return Err(error),
    };
    let mut committed = CURRENT.take().expect("active speculative proof archive");
    if !committed.matching || committed.failed.is_some() {
        return Ok(None);
    }
    committed.probing = parent_probing;
    restore.0 = Some(committed);
    Ok(Some(result))
}

pub(crate) fn probing() -> bool {
    CURRENT.with_borrow(|slot| slot.as_ref().is_some_and(|writer| writer.probing))
}

pub(crate) fn missing_candidate() -> CheckingError {
    CheckingError::ModuleArtifact("missing subproof for speculative replay".into())
}

fn facts<'a>(req: &'a ObviousRequest<'_>) -> &'a [Fact] {
    req.auto_imports.as_deref().map_or(&[], |buf| &buf[..])
}

fn word(bytes: &mut &[u8]) -> Option<usize> {
    let (n, rest) = bytes.split_at_checked(4)?;
    *bytes = rest;
    Some(u32::from_le_bytes(n.try_into().ok()?) as usize)
}

fn put(bytes: &mut Vec<u8>, n: usize) -> Option<()> {
    bytes.extend_from_slice(&u32::try_from(n).ok()?.to_le_bytes());
    Some(())
}

fn binding(req: &ObviousRequest<'_>, kind: Kind, base: usize) -> Option<Vec<u8>> {
    // Callers with extra proof sources need their own policy, not a wider
    // interpretation of these frames.
    if req.notions.is_some()
        || !req.definition_views.is_empty()
        || (kind == Kind::Definition)
            != (req.requirement == ProofRequirement::MustUseCanonicalDefinition)
        || base > MAX_SLOTS
        || req.imports.len() > MAX_SLOTS
        || req.local_def_outer_positions.len() > MAX_SLOTS
    {
        return None;
    }
    let mut out = vec![kind as u8];
    put(&mut out, base)?;
    put(&mut out, req.imports.len())?;
    for (ix, fact) in req.imports {
        if ix.0 >= base || facts(req).get(ix.0) != Some(fact) {
            return None;
        }
        put(&mut out, ix.0)?;
    }
    put(&mut out, req.local_def_outer_positions.len())?;
    for &position in req.local_def_outer_positions {
        put(&mut out, position)?;
    }
    Some(out)
}

/// The prefix is the current theorem's slot namespace. Its presence never
/// authorizes a previous step's imports. A reference must be cited here or
/// be an available canonical view in this step's visible definition closure.
fn permitted(
    req: &ObviousRequest<'_>,
    table: &[Fact],
    used: &BTreeSet<ImportIx>,
    hyps: &BTreeSet<HypothesisIx>,
) -> bool {
    let prefix_len = facts(req).len();
    let require_definition = req.requirement == ProofRequirement::MustUseCanonicalDefinition;
    let mut canonical = false;
    for ix in used {
        let Some(fact) = table.get(ix.0) else {
            return false;
        };
        // Only local_candidate can extend this table. Every added slot was
        // resolved by name and index in this request's canonical views and
        // checked for duplicates. It counts here only if the proof uses it.
        if ix.0 >= prefix_len {
            canonical = true;
            continue;
        }
        let cited = req.imports.iter().any(|(slot, f)| slot == ix && f == fact);
        if cited && (!require_definition || canonical) {
            continue;
        }
        let definition = req
            .definition_map
            .is_some_and(|map| map.values().any(|views| views.contains(fact)));
        // A definition can share an anonymous slot, never an uncited
        // declaration or a solver slot with an equal statement.
        if !cited
            && (!definition
                || req.imports.iter().any(|(_, cited)| cited == fact)
                || req
                    .auto_imports
                    .as_deref()
                    .and_then(|buf| buf.anonymous_slot(fact))
                    != Some(*ix))
        {
            return false;
        }
        canonical |= definition;
    }
    !require_definition
        || canonical
        || req.local_def_outer_positions.iter().any(|&pos| {
            let count = req.ctx.hypotheses().len();
            pos < count && hyps.contains(&HypothesisIx(count - 1 - pos))
        })
}

impl Writer {
    /// Only canonical definitions may be lazily added by these searches.
    /// Store their source address so the decoder can fetch the current fact.
    fn encode_local(
        &self,
        req: &ObviousRequest<'_>,
        base: usize,
        mut meta: Vec<u8>,
        proof: &Proof,
    ) -> Option<Vec<u8>> {
        let imports = facts(req);
        if imports.len() > MAX_SLOTS {
            return None;
        }
        let added = imports.get(base..)?;
        put(&mut meta, added.len())?;
        for fact in added {
            let (head, index) = req
                .definition_map?
                .iter()
                .find_map(|(id, views)| views.iter().position(|f| f == fact).map(|i| (id, i)))?;
            let name = self.names.encode(head)?;
            put(&mut meta, name.len())?;
            meta.extend_from_slice(&name);
            put(&mut meta, index)?;
        }
        let record = certificate::ProofRecord {
            derivation: proof.derivation().clone(),
            imports: imports.to_vec(),
            context: req.ctx.types().clone(),
            hypotheses: req.ctx.hypotheses().to_vec(),
            goal: req.goal.clone(),
        };
        let bytes = certificate::encode(&[record], |id| self.names.encode(id), LIMITS).ok()?;
        if meta.len().checked_add(bytes.len())? > MAX_FRAME {
            return None;
        }
        meta.extend_from_slice(&bytes);
        Some(meta)
    }

    fn local_candidate(
        &self,
        req: &ObviousRequest<'_>,
        meta: &[u8],
    ) -> Option<(Proof, Vec<Fact>, usize)> {
        if !self.matching {
            return None;
        }
        let mut input = self.bytes.get(self.verified..)?.strip_prefix(TAG)?;
        let size = word(&mut input)?;
        if size > MAX_FRAME {
            return None;
        }
        let mut frame = input.get(..size)?.strip_prefix(meta)?;
        let count = word(&mut frame)?;
        let prefix = facts(req);
        if prefix.len().checked_add(count)? > MAX_SLOTS
            || count > frame.len() / 16
            || (req.auto_imports.is_none() && count != 0)
        {
            return None;
        }
        // Most steps add no definition. Reuse their immutable table during
        // replay and stage a private copy only on the first actual addition.
        let mut imports = Cow::Borrowed(prefix);
        for _ in 0..count {
            let n = word(&mut frame)?;
            let (name, tail) = frame.split_at_checked(n)?;
            frame = tail;
            let head = self.names.decode(name)?;
            let index = word(&mut frame)?;
            let fact = req.definition_map?.get(&head)?.get(index)?;
            // Match the writer's interning policy. A named prefix slot
            // is not a substitute for an anonymous definition.
            if req.imports.iter().any(|(_, cited)| cited == fact)
                || req.auto_imports.as_deref()?.anonymous_slot(fact).is_some()
                || imports[prefix.len()..].contains(fact)
            {
                return None;
            }
            imports.to_mut().push(fact.clone());
        }
        let ctx = req.ctx;
        let decoded =
            certificate::decode(frame, ctx.global_typing(), |b| self.names.decode(b), LIMITS)
                .ok()?;
        let [candidate] = decoded.as_slice() else {
            return None;
        };
        let (used, hyps) = candidate
            .dependencies_with_foundation(crate::certificates::logical_foundation)
            .ok()?;
        if !permitted(req, &imports, &used, &hyps) {
            return None;
        }
        let proof = candidate
            .replay(
                ctx.foundation(),
                ctx.global_typing(),
                &imports,
                ctx.types(),
                ctx.hypotheses(),
                req.goal,
            )
            .ok()?;
        let added = match imports {
            Cow::Borrowed(_) => Vec::new(),
            Cow::Owned(mut all) => all.split_off(prefix.len()),
        };
        Some((proof, added, TAG.len() + 4 + size))
    }

    fn save_local(&mut self, req: &ObviousRequest<'_>, base: usize, meta: Vec<u8>, proof: &Proof) {
        let Some(bytes) = self.encode_local(req, base, meta, proof) else {
            self.failed = Some("cannot encode local proof and its definition sources".into());
            return;
        };
        if bytes.len() + TAG.len() + 4 > MAX_BYTES.saturating_sub(self.verified) {
            self.failed = Some("module proof archive exceeds 256 MiB".into());
            return;
        }
        self.append(TAG);
        self.append(&(bytes.len() as u32).to_le_bytes());
        self.append(&bytes);
        self.records += 1;
    }
}

/// Local subgoals with either no imports or a fixed, dense table supplied
/// entirely by the enclosing source rule.
pub(crate) fn plain(
    kind: Kind,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    imports: &[(ImportIx, Fact)],
) -> Result<ObviousRunReport, CheckingError> {
    let mut table = Vec::with_capacity(imports.len());
    for (ix, fact) in imports {
        if ix.0 != table.len() {
            return Err(CheckingError::KernelReplayFailed(
                "noncontiguous source imports".into(),
            ));
        }
        table.push(fact.clone());
    }
    let limits = ObviousLimits::default();
    let (budget, max_depth) = if matches!(kind, Kind::ByCase | Kind::Inductive | Kind::ReplacePred)
    {
        (
            ObviousBudget {
                focused_work_limit: 50_000,
                refutation_work_limit: 50_000,
                conversion_pool: felix_kernel::ConversionPool::new(2_000_000),
                ground_term_limit: 4_096,
                branch_node_limit: 64,
                rule_instance_limit: 256,
                fact_domain_limit: 2,
            },
            16,
        )
    } else {
        (
            ObviousBudget {
                conversion_pool: limits.conversion_pool,
                ..ObviousBudget::default()
            },
            limits.max_depth,
        )
    };
    run(
        kind,
        ObviousRequest {
            ctx,
            imports,
            definition_map: None,
            definition_views: &[],
            local_def_outer_positions: &[],
            notions: None,
            auto_imports: Some(&mut table),
            goal,
            requirement: ProofRequirement::AnyObviousProof,
            budget,
            policy: SearchPolicy::production(),
            max_depth,
        },
        None,
    )
}

pub(crate) fn note_search() {
    super::OBVIOUS_SEARCHES.set(super::obvious_search_count().saturating_add(1));
    CURRENT.with_borrow(|slot| {
        if let Some(writer) = slot {
            writer
                .obvious_searches
                .set(writer.obvious_searches.get().saturating_add(1));
        }
    });
}

/// Return a proof only after a single replay against the source obligation.
/// The surrounding theorem is still assembled and checked independently.
pub(crate) fn run(
    kind: Kind,
    mut req: ObviousRequest<'_>,
    trace: Option<&mut RuleTrace>,
) -> Result<ObviousRunReport, CheckingError> {
    let base = facts(&req).len();
    let standalone = matches!(kind, Kind::ReplacePred | Kind::Inductive);
    let Some(meta) = binding(&req, kind, base) else {
        if standalone {
            return Err(CheckingError::KernelReplayFailed(
                "unexpected auxiliary proof sources".into(),
            ));
        }
        if probing() {
            return Err(missing_candidate());
        }
        return Ok(run_with_trace(req, trace));
    };
    let mut active = false;
    let hit = CURRENT.with_borrow_mut(|slot| {
        let writer = slot.as_mut()?;
        writer.flush();
        if writer.failed.is_some() {
            return None;
        }
        active = true;
        if let Some((proof, added, len)) = writer.local_candidate(&req, &meta) {
            if let Some(buf) = req.auto_imports.as_deref_mut() {
                for fact in added {
                    buf.push_anonymous(fact);
                }
            }
            writer.verified += len;
            writer.records += 1;
            writer.obvious_hits += 1;
            return Some(proof);
        }
        None
    });
    if let Some(proof) = hit {
        return Ok(ObviousRunReport {
            result: Ok(proof),
            statistics: Default::default(),
            remaining_pool: req.budget.conversion_pool,
        });
    }
    if probing() {
        return Err(missing_candidate());
    }
    let report = run_with_trace(
        ObviousRequest {
            auto_imports: req.auto_imports.as_deref_mut(),
            ..req
        },
        trace,
    );
    if let (true, Ok(proof)) = (active || standalone, &report.result) {
        if let Err(err) =
            crate::declaration::replay::scoped_solver(req.ctx, facts(&req), proof, req.goal)
        {
            if let Some(buf) = req.auto_imports {
                buf.truncate(base);
            }
            return Err(err);
        }
        if active {
            CURRENT.with_borrow_mut(|slot| {
                slot.as_mut()
                    .expect("active proof archive")
                    .save_local(&req, base, meta, proof);
            });
        }
    }
    Ok(report)
}
