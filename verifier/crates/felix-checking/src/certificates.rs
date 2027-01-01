//! Candidate proofs are consumed in source traversal order. Only the current
//! solver problem supplies the expected goal, local context and premise table.
//! Recording a candidate does not publish it. The caller commits either a
//! clean module or the evidence up to the last completed declaration.
pub(crate) mod admission;
use crate::{GlobalId, ModuleDriver, VerificationPolicy};
use felix_core::{DecoderLimits, FrozenCheckedCore, ScopedCheckedCore};
use felix_kernel::certificate::{self, ProofRecord};
use felix_kernel::ProofContext;
use felix_solver::{
    IncompleteReason, PremiseSource, SolveOutcome, SolveStats, SolvedProof, SolverProblem,
};
use std::{collections::BTreeMap, sync::Arc};

// v2 stores only premise indices and a kernel DAG. In particular the solver's
// node estimate is not an input to either replay or lemma compression.
pub(crate) const MAGIC: &[u8; 8] = b"FLXSOL02";
pub(crate) const MAX_JOURNAL_BYTES: usize = 256 << 20;
const LIMITS: DecoderLimits = DecoderLimits {
    maximum_depth: 2048,
    ..DecoderLimits::standard()
};
const MAX_FRAME_BYTES: usize = LIMITS.maximum_input_bytes as usize;
pub(crate) const MAX_SLOTS: usize = LIMITS.maximum_list_elements as usize;

/// Both search engines construct these logical steps directly. In particular,
/// the kernel's double_negation_elimination_proof expands to a foundation leaf.
pub(crate) fn logical_foundation(tag: felix_core::FoundationAxiomTag) -> bool {
    use felix_core::FoundationAxiomTag::{DoubleNegationElim, PropositionalExtensionality};
    matches!(tag, DoubleNegationElim | PropositionalExtensionality)
}

/// The upper half of the numeric global namespace is reserved for builtins.
/// Other globals carry their canonical module path digest and local ordinal.
#[derive(Debug, Default)]
pub struct GlobalNames {
    by_owner: BTreeMap<u32, [u8; 32]>,
    by_path: BTreeMap<[u8; 32], u32>,
}

impl GlobalNames {
    pub fn new(owners: impl IntoIterator<Item = (u32, [u8; 32])>) -> Result<Self, &'static str> {
        let mut names = Self::default();
        for (owner, path) in owners {
            if owner >= (1 << 31)
                || names.by_owner.insert(owner, path).is_some()
                || names.by_path.insert(path, owner).is_some()
            {
                return Err("duplicate or invalid module identity");
            }
        }
        Ok(names)
    }

    pub fn encode(&self, id: &GlobalId) -> Option<Vec<u8>> {
        if id.0 >> 63 != 0 {
            return Some(id.0.to_be_bytes().to_vec());
        }
        let mut bytes = self.by_owner.get(&((id.0 >> 32) as u32))?.to_vec();
        bytes.extend_from_slice(&(id.0 as u32).to_be_bytes());
        Some(bytes)
    }

    pub fn decode(&self, bytes: &[u8]) -> Option<GlobalId> {
        match bytes.len() {
            8 => {
                let id = u64::from_be_bytes(bytes.try_into().ok()?);
                (id >> 63 != 0).then_some(GlobalId(id))
            }
            36 => {
                let path: &[u8; 32] = bytes[..32].try_into().ok()?;
                let owner = *self.by_path.get(path)?;
                let ordinal = u32::from_be_bytes(bytes[32..].try_into().ok()?);
                Some(GlobalId((u64::from(owner) << 32) | u64::from(ordinal)))
            }
            _ => None,
        }
    }

    pub(crate) fn path(&self, owner: u32) -> Option<&[u8; 32]> {
        self.by_owner.get(&owner)
    }
}

#[derive(Default, Clone, Debug)]
pub(crate) struct ModuleProofs {
    names: Option<Arc<GlobalNames>>,
    journal: Option<Journal>,
    searches: usize,
    hits: usize,
    admitted: usize,
    #[cfg(feature = "workload")]
    pub(crate) survey: crate::workload::Survey,
}

#[derive(Clone, Debug)]
struct Journal {
    recognized: bool,
    input: Arc<Vec<u8>>,
    cursor: usize,
    // None while every consumed frame is an exact hit. Allocate a replacement
    // stream only on the first miss, preserving the previously checked prefix.
    output: Option<Arc<Vec<u8>>>,
    // Includes a resumed prefix. A retry is not a second stored proof.
    records: usize,
    error: Option<String>,
}

#[derive(Debug)]
pub struct ProofResults {
    pub searches: usize,
    pub hits: usize,
    /// Newly admitted solver proofs, excluding retries and replay hits.
    pub admitted: usize,
    pub complete_hit: bool,
    pub bytes: Result<Vec<u8>, String>,
}

impl ModuleDriver {
    /// Stable names are also needed on a cold run without a disk store.
    pub fn configure_proofs(
        &mut self,
        names: Arc<GlobalNames>,
        persist: bool,
        existing: Option<&[u8]>,
    ) {
        self.configure_owned_proofs(
            names,
            persist,
            existing
                .filter(|bytes| persist && bytes.len() <= MAX_JOURNAL_BYTES)
                .map(<[u8]>::to_vec),
        );
    }

    pub fn configure_owned_proofs(
        &mut self,
        names: Arc<GlobalNames>,
        persist: bool,
        existing: Option<Vec<u8>>,
    ) {
        self.certificates = ModuleProofs {
            names: Some(names),
            journal: persist.then(|| Journal::new(existing)),
            ..Default::default()
        };
    }

    pub fn take_proof_results(&mut self) -> ProofResults {
        let state = std::mem::take(&mut self.certificates);
        #[cfg(feature = "workload")]
        state
            .survey
            .finish(self.last_block_location(), self.solver_policy());
        let mut complete_hit = false;
        let bytes = match state.journal {
            None => Ok(vec![]),
            Some(journal) => {
                complete_hit = journal.recognized
                    && state.searches == 0
                    && journal.cursor == journal.input.len()
                    && journal.error.is_none();
                journal.finish()
            }
        };
        ProofResults {
            searches: state.searches,
            hits: state.hits,
            admitted: state.admitted,
            complete_hit,
            bytes,
        }
    }
}

/// The receipt owns the actual replay result. Its private fields prevent an
/// engine from substituting a different proof or choosing its own trust level.
#[derive(Debug)]
pub(crate) struct ReplayReceipt<'a> {
    problem: &'a SolverProblem<'a, GlobalId>,
    solved: SolvedProof<GlobalId>,
    usage: certificate::ProofDependencies,
}

impl ReplayReceipt<'_> {
    pub(crate) fn usage(&self) -> &certificate::ProofDependencies {
        &self.usage
    }

    /// Check identity while the source problem is still borrowed. Replay has
    /// already rejected every reference to a slot before import_base.
    pub(crate) fn matches<'p>(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        base: usize,
        fact: impl Fn(usize) -> Option<&'p FrozenCheckedCore<GlobalId>>,
    ) -> bool {
        std::ptr::eq(self.problem.ctx, ctx)
            && std::ptr::eq(self.problem.goal, goal)
            && self.problem.import_base == base
            && self.solved.used_premises.iter().all(|&i| {
                self.problem
                    .premises
                    .get(i)
                    .zip(fact(i))
                    .is_some_and(|(p, current)| std::ptr::eq(p.fact, current))
            })
    }
}

#[derive(Debug)]
pub(crate) enum Solution<'a> {
    Fresh(SolvedProof<GlobalId>),
    Replayed(ReplayReceipt<'a>),
}

impl Solution<'_> {
    pub(crate) fn solved(&self) -> &SolvedProof<GlobalId> {
        match self {
            Self::Fresh(solved) => solved,
            Self::Replayed(receipt) => &receipt.solved,
        }
    }
}

impl From<SolvedProof<GlobalId>> for Solution<'_> {
    fn from(proof: SolvedProof<GlobalId>) -> Self {
        Self::Fresh(proof)
    }
}

/// The expanded search gets its own budget. Report the cost of both attempts
/// for this obligation, retaining only the final proof and its node count.
pub(crate) fn retry_incomplete(
    first: SolveOutcome<GlobalId>,
    retry: impl FnOnce() -> SolveOutcome<GlobalId>,
) -> SolveOutcome<GlobalId> {
    let SolveOutcome::Incomplete {
        stats: prior,
        reason,
    } = first
    else {
        return first;
    };
    if reason.is_rejected() {
        return first;
    }
    let mut outcome = retry();
    let stats = match &mut outcome {
        SolveOutcome::Proved(proof) => &mut proof.stats,
        SolveOutcome::Incomplete { stats, .. } => {
            stats.proof_nodes = 0;
            stats
        }
    };
    stats.work_used = stats.work_used.saturating_add(prior.work_used);
    stats.clauses_generated = stats
        .clauses_generated
        .saturating_add(prior.clauses_generated);
    stats.elapsed = stats.elapsed.saturating_add(prior.elapsed);
    outcome
}

impl ModuleProofs {
    /// The consumed portion of input, or the replacement after any repair.
    /// A candidate that has not yet been tried must never enter a checkpoint.
    pub(crate) fn committed_search(&self) -> Option<(&[u8], usize)> {
        let journal = self.journal.as_ref()?;
        if journal.error.is_some() {
            return None;
        }
        let bytes = journal.output.as_ref().map_or_else(
            || &journal.input[..journal.cursor],
            |output| output.as_slice(),
        );
        Some((bytes, journal.records))
    }

    pub(crate) fn resume_search(&mut self, bytes: Vec<u8>, records: usize) {
        let journal = self.journal.as_mut().expect("recording search proofs");
        assert!(!journal.recognized && journal.output.is_none() && journal.records == 0);
        // Keep this as output only. Even the first proof of the changed
        // suffix must not probe candidates from the previous source.
        journal.output = Some(Arc::new(bytes));
        journal.records = records;
    }

    /// Publish the original, unsealed proof only after checker admission.
    pub(crate) fn record_admitted(
        &mut self,
        problem: &SolverProblem<'_, GlobalId>,
        prefix: &[FrozenCheckedCore<GlobalId>],
        solution: &Solution<'_>,
    ) {
        if matches!(solution, Solution::Fresh(_)) {
            self.admitted += 1;
        }
        if let (Some(names), Some(journal), Solution::Fresh(solved)) =
            (&self.names, &mut self.journal, solution)
        {
            if journal.error.is_none() {
                if let Err(err) = journal.record(names, problem, prefix, solved) {
                    journal.error = Some(err);
                }
            }
        }
    }

    pub(crate) fn module_path(&self, owner: u32) -> Option<&[u8; 32]> {
        self.names.as_ref()?.path(owner)
    }

    /// A failed speculative probe must leave the next real solver slot intact.
    pub(crate) fn replay_next<'a>(
        &mut self,
        problem: &'a SolverProblem<'a, GlobalId>,
        imports: &[FrozenCheckedCore<GlobalId>],
    ) -> Option<Solution<'a>> {
        let names = self.names.as_ref()?;
        let journal = self.journal.as_mut()?;
        let start = journal.cursor;
        let result = journal.next().and_then(|frame| {
            replay(frame, names, problem, imports).map(|proved| (frame.len(), proved))
        });
        let Some((size, (solved, usage))) = result else {
            journal.cursor = start;
            return None;
        };
        self.hits += 1;
        journal.keep_frame(size);
        Some(Solution::Replayed(ReplayReceipt {
            problem,
            solved,
            usage,
        }))
    }

    pub(crate) fn solve<'a>(
        &mut self,
        problem: &'a SolverProblem<'a, GlobalId>,
        policy: &VerificationPolicy,
        imports: &[FrozenCheckedCore<GlobalId>],
        direct_count: usize,
    ) -> Result<Solution<'a>, (IncompleteReason, SolveStats)> {
        if let Some(solution) = self.replay_next(problem, imports) {
            return Ok(solution);
        }
        if let Some(journal) = &mut self.journal {
            let start = journal.cursor;
            // Consume this obligation's invalid frame before replacing it.
            journal.next();
            journal.begin_rewrite(start);
        }
        // One proof frame per source obligation. Both searches use indices
        // from the same checker-authorized table, direct premises first.
        let direct = SolverProblem {
            premises: &problem.premises[..direct_count],
            ..*problem
        };
        let mut outcome = self.search(&direct, policy);
        if direct_count < problem.premises.len() {
            outcome = retry_incomplete(outcome, || self.search(problem, policy));
        }
        match outcome {
            SolveOutcome::Proved(solved) => Ok(Solution::Fresh(solved)),
            SolveOutcome::Incomplete { reason, stats } => Err((reason, stats)),
        }
    }

    fn search(
        &mut self,
        problem: &SolverProblem<'_, GlobalId>,
        policy: &VerificationPolicy,
    ) -> SolveOutcome<GlobalId> {
        self.searches += 1;
        let search = || {
            #[cfg(feature = "guidance")]
            if let Some(guidance) = policy.guidance() {
                return felix_solver::solve_guided(problem, &policy.config, guidance);
            }
            felix_solver::solve(problem, &policy.config)
        };
        #[cfg(feature = "workload")]
        if crate::workload::enabled(policy) {
            return self.survey.search(problem.premises.len(), search);
        }
        search()
    }
}

impl Journal {
    fn new(existing: Option<Vec<u8>>) -> Self {
        let payload =
            existing.filter(|bytes| bytes.len() <= MAX_JOURNAL_BYTES && bytes.starts_with(MAGIC));
        Self {
            recognized: payload.is_some(),
            input: Arc::new(payload.unwrap_or_else(|| MAGIC.to_vec())),
            cursor: MAGIC.len(),
            output: None,
            records: 0,
            error: None,
        }
    }

    fn begin_rewrite(&mut self, start: usize) {
        self.output
            .get_or_insert_with(|| Arc::new(self.input[..start].to_vec()));
    }

    fn finish(self) -> Result<Vec<u8>, String> {
        if let Some(error) = self.error {
            return Err(error);
        }
        if let Some(output) = self.output {
            return Ok(Arc::unwrap_or_clone(output));
        }
        let mut original = Arc::unwrap_or_clone(self.input);
        original.truncate(self.cursor);
        Ok(original)
    }

    fn next(&mut self) -> Option<&[u8]> {
        let mut tail = self.input.get(self.cursor..)?;
        let size = read_word(&mut tail)?;
        let frame = tail.get(..size)?;
        self.cursor += 4 + size;
        (size <= MAX_FRAME_BYTES).then_some(frame)
    }

    fn keep_frame(&mut self, len: usize) {
        self.records += 1;
        let Some(output) = &mut self.output else {
            return;
        };
        if self.error.is_some() {
            return;
        }
        // A freshly solved frame may be larger than the old frame it replaced.
        // Check the combined output size when copying subsequent hits, too.
        if let Err(error) = admit_append(output.len(), len) {
            self.error = Some(error);
            return;
        }
        let start = self.cursor - len - 4;
        Arc::make_mut(output).extend_from_slice(&self.input[start..self.cursor]);
    }

    fn record(
        &mut self,
        names: &GlobalNames,
        problem: &SolverProblem<'_, GlobalId>,
        prefix: &[FrozenCheckedCore<GlobalId>],
        solved: &SolvedProof<GlobalId>,
    ) -> Result<(), String> {
        let imports = current_imports(problem, prefix, &solved.used_premises)
            .ok_or("invalid premise slot")?;
        let record = ProofRecord {
            imports,
            derivation: solved.proof.derivation().clone(),
            context: problem.ctx.types().clone(),
            hypotheses: problem.ctx.hypotheses().to_vec(),
            goal: problem.goal.clone(),
        };
        let proof = certificate::encode(&[record], |id| names.encode(id), LIMITS)
            .map_err(|e| e.to_string())?;
        let size = proof.len() + 4 + 4 * solved.used_premises.len();
        let replacement = self.output.as_mut().ok_or("missing replacement stream")?;
        admit_append(replacement.len(), size)?;
        let output = Arc::make_mut(replacement);
        let mut push = |n: usize| -> Result<(), String> {
            output.extend_from_slice(
                &u32::try_from(n)
                    .map_err(|_| "certificate integer overflow")?
                    .to_be_bytes(),
            );
            Ok(())
        };
        push(size)?;
        push(solved.used_premises.len())?;
        for &slot in &solved.used_premises {
            push(slot)?;
        }
        output.extend_from_slice(&proof);
        self.records += 1;
        Ok(())
    }
}

fn admit_append(current: usize, frame: usize) -> Result<(), String> {
    if frame > MAX_FRAME_BYTES || frame + 4 > MAX_JOURNAL_BYTES.saturating_sub(current) {
        return Err("module proof limit".into());
    }
    Ok(())
}

fn read_word(input: &mut &[u8]) -> Option<usize> {
    let (word, rest) = input.split_at_checked(4)?;
    *input = rest;
    Some(u32::from_be_bytes(word.try_into().ok()?) as usize)
}

pub(crate) fn current_imports(
    problem: &SolverProblem<'_, GlobalId>,
    prefix: &[FrozenCheckedCore<GlobalId>],
    slots: &[usize],
) -> Option<Vec<FrozenCheckedCore<GlobalId>>> {
    if prefix.len() != problem.import_base {
        return None;
    }
    admission::validate_slots(prefix.len(), problem.premises.len(), slots, |i| {
        problem.premises[i].source
    })
    .ok()?;
    let mut imports = prefix.to_vec();
    imports.extend(slots.iter().map(|&i| problem.premises[i].fact.clone()));
    Some(imports)
}

fn replay(
    mut frame: &[u8],
    names: &GlobalNames,
    problem: &SolverProblem<'_, GlobalId>,
    prefix: &[FrozenCheckedCore<GlobalId>],
) -> Option<(SolvedProof<GlobalId>, certificate::ProofDependencies)> {
    if frame.len() > MAX_FRAME_BYTES {
        return None;
    }
    let count = read_word(&mut frame)?;
    if count > problem.premises.len()
        || count > frame.len() / 4
        || prefix.len() != problem.import_base
        || prefix.len().checked_add(count)? > MAX_SLOTS
    {
        return None;
    }
    let used_premises = (0..count)
        .map(|_| read_word(&mut frame))
        .collect::<Option<Vec<_>>>()?;
    let imports = current_imports(problem, prefix, &used_premises)?;
    let ctx = problem.ctx;
    let candidates =
        certificate::decode(frame, ctx.global_typing(), |b| names.decode(b), LIMITS).ok()?;
    let [candidate] = candidates.as_slice() else {
        return None;
    };
    let usage = candidate.inspect_dependencies().ok()?;
    admission::validate_dependencies(
        &usage,
        problem.import_base,
        imports.len(),
        problem.premises.iter().map(|p| p.source),
    )
    .ok()?;
    let proof = candidate
        .replay(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            problem.goal,
        )
        .ok()?;
    Some((
        SolvedProof {
            proof,
            used_premises,
            engine: "certificate",
            stats: SolveStats::default(),
        },
        usage,
    ))
}

#[cfg(test)]
pub(crate) fn test_frame(
    problem: &SolverProblem<'_, GlobalId>,
    solved: &SolvedProof<GlobalId>,
) -> Result<Vec<u8>, String> {
    let mut j = Journal::new(None);
    j.begin_rewrite(MAGIC.len());
    j.record(&GlobalNames::default(), problem, &[], solved)?;
    j.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_kernel::{imported_proof, truth_introduction_proof, ImportIx, ProofContext};
    use felix_solver::{SolverConfig, SolverPremise, SolverTaskMode};

    #[test]
    fn expanded_search_keeps_its_budget_and_charges_both_attempts() {
        use felix_core::{CanonicalTerm, CoreType, GlobalTyping};
        let ctx = ProofContext::root(
            ModuleDriver::new().foundation().clone(),
            GlobalTyping::from_lookup(|_: &GlobalId| Some(CoreType::Prop)),
        );
        let goal = ctx
            .scoped_term(&CanonicalTerm::Global(GlobalId(1)))
            .unwrap();
        let other = ctx
            .scoped_term(&CanonicalTerm::Truth)
            .unwrap()
            .close()
            .unwrap();
        let fact = goal.close().unwrap();
        let premises = [
            SolverPremise {
                name: "other",
                fact: &other,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "target",
                fact: &fact,
                source: PremiseSource::Imported,
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let mut policy = SolverConfig {
            enable_congruence: false,
            enable_prop_inst: false,
            enable_superposition: false,
            ..SolverConfig::enabled_default()
        };
        policy.budget.max_work = 2;
        let policy = VerificationPolicy::new(policy);
        let mut proofs = ModuleProofs::default();
        let solved = proofs.solve(&problem, &policy, &[], 1).unwrap();
        assert_eq!(proofs.searches, 2);
        assert_eq!(solved.solved().stats.work_used, 3);
        assert_eq!(solved.solved().stats.proof_nodes, 1);
        assert_eq!(solved.solved().used_premises, [1]);

        let reversed = [premises[1], premises[0]];
        let direct = SolverProblem {
            premises: &reversed,
            ..problem
        };
        let solved = proofs.solve(&direct, &policy, &[], 1).unwrap();
        assert_eq!(proofs.searches, 3);
        assert_eq!(solved.solved().stats.work_used, 1);
        assert_eq!(solved.solved().used_premises, [0]);
    }

    #[test]
    fn no_premise_expansion_can_mask_a_rejected_proof() {
        use felix_solver::RejectionReason::*;
        for why in [Kernel, Premise, GoalMismatch] {
            let failed = SolveOutcome::Incomplete {
                reason: IncompleteReason::Rejected(why),
                stats: SolveStats {
                    work_used: 13,
                    ..SolveStats::default()
                },
            };
            let outcome = retry_incomplete(failed, || panic!("must not retry a rejected proof"));
            assert!(
                matches!(outcome, SolveOutcome::Incomplete { reason: IncompleteReason::Rejected(r), stats } if r == why && stats.work_used == 13)
            );
        }
    }

    #[test]
    fn incomplete_retry_preserves_final_reason_and_all_search_costs() {
        use std::time::Duration;
        let first = SolveOutcome::Incomplete {
            reason: IncompleteReason::BudgetExhausted,
            stats: SolveStats {
                work_used: 17,
                clauses_generated: 5,
                proof_nodes: 8,
                elapsed: Duration::from_nanos(91),
            },
        };
        let outcome = retry_incomplete(first, || SolveOutcome::Incomplete {
            reason: IncompleteReason::ClauseLimit,
            stats: SolveStats {
                work_used: 13,
                clauses_generated: 7,
                proof_nodes: 4,
                elapsed: Duration::from_nanos(56),
            },
        });
        let SolveOutcome::Incomplete { reason, stats } = outcome else {
            panic!("expected incomplete search");
        };
        assert_eq!(reason, IncompleteReason::ClauseLimit);
        assert_eq!(stats.work_used, 30);
        assert_eq!(stats.clauses_generated, 12);
        assert_eq!(stats.elapsed, Duration::from_nanos(147));
        assert_eq!(stats.proof_nodes, 0);
    }

    #[test]
    fn a_hit_reuses_owned_storage_and_a_miss_only_rewrites_its_suffix() {
        let mut bytes = MAGIC.to_vec();
        for item in [1, 2, 3] {
            bytes.extend_from_slice(&[0, 0, 0, 1, item]);
        }
        let original = bytes.as_ptr();
        let mut journal = Journal::new(Some(bytes));
        for item in [1, 2, 3] {
            assert_eq!(journal.next(), Some([item].as_slice()));
            journal.keep_frame(1);
        }
        let mut bytes = journal.finish().unwrap();
        assert_eq!(bytes.as_ptr(), original);
        let mut journal = Journal::new(Some(bytes.clone()));
        assert_eq!(journal.next(), Some([1].as_slice()));
        journal.keep_frame(1);
        let start = journal.cursor;
        assert_eq!(journal.next(), Some([2].as_slice()));
        journal.begin_rewrite(start);
        Arc::make_mut(journal.output.as_mut().unwrap()).extend_from_slice(&[0, 0, 0, 1, 9]);
        assert_eq!(journal.next(), Some([3].as_slice()));
        journal.keep_frame(1);
        bytes[start + 4] = 9;
        assert_eq!(journal.finish().unwrap(), bytes);
    }

    #[test]
    fn empty_module_needs_a_current_header_for_a_complete_hit() {
        let mut driver = ModuleDriver::new();
        for (bytes, expected) in [
            (None, false),
            (Some(Vec::new()), false),
            (Some(b"FLXSOL01".to_vec()), false),
            (Some(MAGIC.to_vec()), true),
            (Some([MAGIC.as_slice(), &[1]].concat()), false),
        ] {
            driver.configure_owned_proofs(Arc::default(), true, bytes);
            assert_eq!(driver.take_proof_results().complete_hit, expected);
        }
    }

    #[test]
    fn both_new_and_reused_frames_share_output_limits() {
        let exact = MAX_JOURNAL_BYTES - MAX_FRAME_BYTES - 4;
        assert!(admit_append(exact, MAX_FRAME_BYTES).is_ok());
        assert!(admit_append(exact + 1, MAX_FRAME_BYTES).is_err());
        assert!(admit_append(0, MAX_FRAME_BYTES + 1).is_err());
        assert!(admit_append(usize::MAX, usize::MAX).is_err());
        assert!(!Journal::new(Some(b"FLXSOL01".to_vec())).recognized);
        let mut old = MAGIC.to_vec();
        old.extend_from_slice(&u32::MAX.to_be_bytes());
        assert!(Journal::new(Some(old)).next().is_none());
    }

    #[test]
    fn frames_require_authorized_distinct_slots_and_ignore_search_statistics() {
        let driver = ModuleDriver::new();
        let ctx = ProofContext::root(
            driver.foundation().clone(),
            felix_core::GlobalTyping::from_lookup(|_: &GlobalId| None),
        );
        let truth = truth_introduction_proof(&ctx).unwrap();
        let fact = truth.statement().close().unwrap();
        let premises = [
            SolverPremise {
                name: "a",
                fact: &fact,
                source: PremiseSource::Imported,
            },
            SolverPremise {
                name: "b",
                fact: &fact,
                source: PremiseSource::Imported,
            },
        ];
        let problem = SolverProblem {
            ctx: &ctx,
            goal: truth.statement(),
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        let names = GlobalNames::default();
        let encode = |nodes| {
            let solved = SolvedProof {
                proof: imported_proof(&ctx, ImportIx(0), &fact),
                used_premises: vec![1],
                engine: "test",
                stats: SolveStats {
                    proof_nodes: nodes,
                    ..SolveStats::default()
                },
            };
            let mut journal = Journal::new(None);
            journal.begin_rewrite(journal.cursor);
            journal.record(&names, &problem, &[], &solved).unwrap();
            journal.finish().unwrap()
        };
        let bytes = encode(usize::MAX);
        assert_eq!(bytes, encode(0));
        let mut input = Journal::new(Some(bytes));
        let frame = input.next().unwrap();
        let (hit, _) = replay(frame, &names, &problem, &[]).unwrap();
        assert_eq!(hit.used_premises, [1]);
        assert_eq!(hit.proof.statement(), truth.statement());
        assert!(current_imports(&problem, &[], &[1, 1]).is_none());
        assert!(current_imports(&problem, &[], &[usize::MAX]).is_none());
        assert!(replay(&u32::MAX.to_be_bytes(), &names, &problem, &[]).is_none());
        assert!(replay(frame, &names, &problem, std::slice::from_ref(&fact)).is_none());
        let mut corrupt = frame.to_vec();
        corrupt[4..8].copy_from_slice(&u32::MAX.to_be_bytes());
        assert!(replay(&corrupt, &names, &problem, &[]).is_none());
    }

    #[test]
    fn stable_ids_are_relocated_without_aliasing_builtins() {
        let a = GlobalNames::new([(1, [42; 32])]).unwrap();
        let b = GlobalNames::new([(71, [42; 32])]).unwrap();
        let id = a.encode(&GlobalId((1 << 32) | 19)).unwrap();
        assert_eq!(b.decode(&id), Some(GlobalId((71 << 32) | 19)));
        assert!(GlobalNames::default().decode(&id).is_none());
        assert!(b.decode(&0u64.to_be_bytes()).is_none());
        assert!(GlobalNames::new([(1, [42; 32]), (2, [42; 32])]).is_err());
    }
}
