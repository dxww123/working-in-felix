//! Source-level proof observations. Never used as proof evidence, replay inputs,
//! visibility decisions or cache keys. Keep the happy path cheap: update a cursor
//! while checking and render terms only on a failure or an outgoing ATP request.
use super::*;
use felix_syntax::{Location, Marker, ProofEnd};
use std::fmt::Write;

mod render;
#[cfg(test)]
mod tests;
use render::{render_type, Renderer};

const NAMES: usize = 64;
const NAME_BYTES: usize = 192;
const CONTEXT_ITEMS: usize = 24;
const REFERENCES: usize = 32;

/// Typed resource usage counter reported on a `ProofDiagnostic`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LimitCounter {
    pub label: &'static str,
    pub used: u64,
    pub limit: u64,
}

impl LimitCounter {
    /// True when usage reached at least half of a non-zero limit.
    pub const fn is_near_limit(&self) -> bool {
        self.limit > 0 && (self.used as u128).saturating_mul(2) >= (self.limit as u128)
    }
}

impl std::fmt::Display for LimitCounter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} {}/{}", self.label, self.used, self.limit)
    }
}

/// Typed reason why the built-in solver did not close an obligation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum SolverIncompleteReason {
    Saturated,
    Budget,
    ClauseLimit,
    ReconstructLimit,
    Unsupported,
    Disabled,
}

impl SolverIncompleteReason {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Saturated => "saturated",
            Self::Budget => "budget",
            Self::ClauseLimit => "clause_limit",
            Self::ReconstructLimit => "reconstruct_limit",
            Self::Unsupported => "unsupported",
            Self::Disabled => "disabled",
        }
    }

    pub(super) fn from_solver_reason(reason: felix_solver::IncompleteReason) -> Option<Self> {
        use felix_solver::IncompleteReason;
        match reason {
            IncompleteReason::Saturated => Some(Self::Saturated),
            IncompleteReason::BudgetExhausted => Some(Self::Budget),
            IncompleteReason::ClauseLimit => Some(Self::ClauseLimit),
            IncompleteReason::ReconstructionLimit => Some(Self::ReconstructLimit),
            IncompleteReason::UnsupportedFragment => Some(Self::Unsupported),
            IncompleteReason::Disabled => Some(Self::Disabled),
            IncompleteReason::Rejected(_) => None,
        }
    }
}

/// Structured built-in solver failure detail attached to an unresolved obligation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SolverIncompleteDetail {
    pub reason: SolverIncompleteReason,
    pub work_used: usize,
    pub clauses_generated: usize,
    pub elapsed_ms: u64,
    pub premise_count: usize,
}

impl SolverIncompleteDetail {
    pub(super) fn from_incomplete(
        reason: felix_solver::IncompleteReason,
        stats: felix_solver::SolveStats,
        premise_count: usize,
    ) -> Option<Self> {
        let reason = SolverIncompleteReason::from_solver_reason(reason)?;
        Some(Self {
            reason,
            work_used: stats.work_used,
            clauses_generated: stats.clauses_generated,
            elapsed_ms: u64::try_from(stats.elapsed.as_millis()).unwrap_or(u64::MAX),
            premise_count,
        })
    }
}

impl std::fmt::Display for SolverIncompleteDetail {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.reason == SolverIncompleteReason::Disabled {
            write!(f, "disabled ({} premises)", self.premise_count)
        } else {
            write!(
                f,
                "{} (work {}, clauses {}, {} ms, {} premises)",
                self.reason.as_str(),
                self.work_used,
                self.clauses_generated,
                self.elapsed_ms,
                self.premise_count
            )
        }
    }
}

/// A bounded, display-only view of a proof step and its actual elaborated target.
/// Locations are scanner anchors. In particular a bare assertion's anchor is
/// its terminating period. An implicit close uses the last explicit step.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ProofDiagnostic {
    pub location: Option<Location>,
    /// Source location of the earlier conflicting binder when a duplicate binder is detected.
    pub prior_binder_location: Option<Location>,
    pub declaration: String,
    pub step_path: Vec<String>,
    /// One-based queue ordinal for deferred ATP; otherwise the current substep.
    pub subgoal: usize,
    pub goal: Option<String>,
    pub bindings: Vec<String>,
    pub hypotheses: Vec<String>,
    /// Explicit references at this step, distinct from the premises sent to ATP.
    pub references: Vec<String>,
    /// Visible closed facts whose entire assertion or one top-level
    /// conjunct equals the goal. Only populated after an unknown reference.
    pub matching_facts: Vec<(String, bool)>,
    pub matches: Vec<String>,
    /// (rule, one-based premise position, instantiated display term).
    /// A branch observation never asserts that the premise is false.
    pub unproved_premises: Vec<(String, usize, String)>,
    pub limits: Vec<LimitCounter>,
    /// The actual cause, even if the compatibility error is ProofStepMismatch.
    pub obvious_failure: Option<ObviousError>,
    /// Structured built-in solver incompleteness detail, if applicable.
    pub solver: Option<SolverIncompleteDetail>,
    pub truncated: bool,
}

impl ProofDiagnostic {
    pub(super) fn heap_bytes(&self) -> usize {
        let lists = [
            &self.step_path,
            &self.bindings,
            &self.hypotheses,
            &self.references,
            &self.matches,
        ];
        self.matching_facts.capacity() * std::mem::size_of::<(String, bool)>()
            + self
                .matching_facts
                .iter()
                .map(|(n, _)| n.capacity())
                .sum::<usize>()
            + self.unproved_premises.capacity() * std::mem::size_of::<(String, usize, String)>()
            + self
                .unproved_premises
                .iter()
                .map(|(s, _, t)| s.capacity() + t.capacity())
                .sum::<usize>()
            + self.limits.capacity() * std::mem::size_of::<LimitCounter>()
            + self.declaration.capacity()
            + self.goal.as_ref().map_or(0, String::capacity)
            + lists
                .iter()
                .map(|xs| {
                    xs.capacity() * std::mem::size_of::<String>()
                        + xs.iter().map(String::capacity).sum::<usize>()
                })
                .sum::<usize>()
    }
}

#[derive(Clone, Debug, Default)]
struct Frame {
    location: Option<Location>,
    kind: &'static str,
    index: usize,
    part: usize,
    names: Vec<String>,
    witnesses: Vec<String>,
    witnesses_truncated: bool,
    depth: usize,
}

#[derive(Clone, Debug, Default)]
pub(super) struct ProofTrace {
    disabled: bool,
    pub(super) full_detail: bool,
    frames: Vec<Frame>,
    /// Names known in this module only. Imported artifacts do not carry
    /// source binder names; those rules are shown with numbered slots.
    parameter_names: BTreeMap<String, Vec<String>>,
    block: Option<Location>,
    marker: String,
    pub(super) pending_location: Option<Location>,
    pub(super) implicit_anchor: Option<Location>,
    pub(super) last_solver_incomplete: Option<SolverIncompleteDetail>,
    pub(super) failure: Option<ProofDiagnostic>,
}

impl ProofTrace {
    pub(super) fn clear_parameters(&mut self) {
        self.parameter_names.clear();
    }
    pub(super) fn enabled(&self) -> bool {
        !self.disabled
    }

    pub(super) fn start_module(&mut self) {
        self.failure = None;
        self.block = None;
        self.pending_location = None;
        self.implicit_anchor = None;
        self.last_solver_incomplete = None;
        self.marker.clear();
        self.frames.clear();
        self.parameter_names.clear();
    }

    pub(super) fn remember_parameters(
        &mut self,
        marker: &str,
        vars: &[String],
        statement: &felix_syntax::Stmt,
    ) {
        if self.disabled
            || marker.is_empty()
            || marker.len() > NAME_BYTES
            || self.parameter_names.len() >= 256
        {
            return;
        }
        // Compiler slots follow the outer-first forall spine. Keep only
        // unambiguous names from its actual header and universal prefixes.
        let mut names = Vec::new();
        let mut remember = |name: &str| {
            if names.len() == 16
                || name.is_empty()
                || name.len() > NAME_BYTES
                || name.starts_with('\0')
            {
                return false;
            }
            names.push(name.to_owned());
            true
        };
        if vars.iter().all(|name| remember(name)) {
            let mut body = statement;
            'outer: for _ in 0..16 {
                let felix_syntax::Stmt::SymbolicQuantified {
                    quantifier: felix_syntax::Quantifier::Universally,
                    vars,
                    body: next,
                    ..
                } = body
                else {
                    break;
                };
                for var in vars {
                    let felix_syntax::VarSymbol::Named { name, .. } = var else {
                        break 'outer;
                    };
                    if !remember(name) {
                        break 'outer;
                    }
                }
                body = next;
            }
        }
        if !names.is_empty() {
            self.parameter_names.insert(marker.to_owned(), names);
        }
    }

    pub(super) fn start_block(&mut self, loc: &Location, marker: Option<&str>) {
        if self.disabled {
            return;
        }
        self.block = Some(loc.clone());
        if let Some(marker) = marker {
            self.marker.clear();
            self.marker.push_str(short(marker));
        }
    }

    pub(super) fn capture_block(
        &mut self,
        elab_loc: Option<&Location>,
        prior_binder_loc: Option<&Location>,
    ) {
        if self.enabled() && self.failure.is_none() && (elab_loc.is_some() || self.block.is_some())
        {
            let mut diag = self.anchor(&self.marker);
            if self.frames.is_empty() {
                if let Some(loc) = elab_loc {
                    diag.location = Some(loc.clone());
                }
                if let Some(prior) = prior_binder_loc {
                    diag.prior_binder_location = Some(prior.clone());
                }
            }
            self.failure = Some(diag);
        }
    }

    pub(super) fn push_frame(&mut self) {
        if self.disabled {
            return;
        }
        let location = self
            .frames
            .last()
            .and_then(|f| f.location.clone())
            .or_else(|| self.implicit_anchor.clone())
            .or_else(|| self.block.clone());
        self.frames.push(Frame {
            location,
            ..Frame::default()
        });
    }

    pub(super) fn pop_frame(&mut self) {
        self.frames.pop();
    }

    pub(super) fn binders(&mut self, scope: &ElaborationScope) {
        let Some(frame) = self.frames.last_mut() else {
            return;
        };
        frame.depth = scope.len();
        frame.names.resize_with(frame.depth.min(NAMES), String::new);
        for (ix, slot) in frame.names.iter_mut().enumerate() {
            let name = scope.name_at_debruijn(ix).unwrap_or_default();
            let visible = if name.starts_with('\0') || name.len() > NAME_BYTES {
                ""
            } else {
                name
            };
            if *slot != visible {
                slot.clear();
                slot.push_str(visible);
            }
        }
    }

    pub(super) fn step(&mut self, proof: &Proof, scope: &ElaborationScope) {
        let Some(frame) = self.frames.last_mut() else {
            return;
        };
        let (kind, loc) = match proof {
            Proof::Omitted(l) => ("Omitted", Some(l)),
            Proof::QedEnd(ProofEnd::Ordinary(Some(l)), _) => ("Qed", Some(l)),
            Proof::QedEnd(ProofEnd::Ordinary(None), _) => ("implicit Qed", None),
            Proof::QedEnd(ProofEnd::Witness(l, _), _) => ("Witness", Some(l)),
            Proof::Contradiction(l, ..) => ("Contradiction", Some(l)),
            Proof::ByCase(l, ..) => ("Case", Some(l)),
            Proof::ByContradiction(l, ..) => ("ByContradiction", Some(l)),
            Proof::BySetInduction(l, ..) => ("BySetInduction", Some(l)),
            Proof::ByOrdInduction(l, ..) => ("ByOrdInduction", Some(l)),
            Proof::ByStructuralInduction(l, ..) => ("ByStructuralInduction", Some(l)),
            Proof::Assume(l, ..) => ("Assume", Some(l)),
            Proof::Fix(l, ..) => ("Fix", Some(l)),
            Proof::Calc(l, ..) => ("Calc", Some(l)),
            Proof::TakeVar(l, ..) | Proof::TakeTyped(l, ..) | Proof::TakeNoun(l, ..) => {
                ("Take", Some(l))
            }
            Proof::Have(l, ..) => ("Have", Some(l)),
            Proof::Since(l, ..) => ("Since", Some(l)),
            Proof::Suffices(l, ..) => ("Suffices", Some(l)),
            Proof::Subclaim(l, ..) => ("Subclaim", Some(l)),
            Proof::Define(l, ..) | Proof::DefineTyped(l, ..) => ("Define", Some(l)),
            Proof::DefineFunction(l, ..) | Proof::DefineFunctionLocal(l, ..) => {
                ("DefineFunction", Some(l))
            }
        };
        frame.kind = kind;
        frame.index += 1;
        frame.part = usize::from(kind == "Since");
        frame.witnesses.clear();
        frame.witnesses_truncated = false;
        let requested = match proof {
            Proof::TakeVar(_, vars, ..) | Proof::TakeTyped(_, vars, ..) => Some(vars),
            Proof::TakeNoun(_, np, ..) => Some(&np.names),
            _ => None,
        };
        if let Some(vars) = requested {
            frame.witnesses_truncated = vars.len() > 4;
            for var in vars.iter().take(4) {
                if let felix_syntax::VarSymbol::Named { name, .. } = var {
                    if name.len() <= NAME_BYTES {
                        frame.witnesses.push(format!("requested witness {name}"));
                    } else {
                        frame.witnesses_truncated = true;
                    }
                }
            }
        }
        if let Some(l) = loc {
            frame.location = Some(l.clone());
        }
        self.binders(scope);
    }

    pub(super) fn since_conclusion(&mut self, loc: &Location) {
        self.located_part(2, loc);
    }

    pub(super) fn part(&mut self, part: usize) {
        if let Some(frame) = self.frames.last_mut() {
            frame.part = part;
        }
    }

    pub(super) fn located_part(&mut self, part: usize, loc: &Location) {
        if let Some(frame) = self.frames.last_mut() {
            frame.part = part;
            frame.location = Some(loc.clone());
        }
    }

    pub(super) fn calc_edge(
        &mut self,
        ix: usize,
        links: &[felix_syntax::abstract_ast::CalcRelationLink],
    ) {
        let Some(link) = links.get(ix) else { return };
        self.located_part(ix + 1, link.relation.location());
    }

    pub(super) fn calc_iff(&mut self, ix: usize, formula: &felix_syntax::Formula) {
        self.located_part(ix + 1, formula.location());
    }

    pub(super) fn anchor(&self, marker: &str) -> ProofDiagnostic {
        let current = self.frames.last();
        let label = short(marker);
        ProofDiagnostic {
            declaration: label.to_owned(),
            location: current
                .and_then(|f| f.location.clone())
                .or_else(|| self.block.clone()),
            subgoal: current.map_or(1, |f| f.part.max(1)),
            step_path: self
                .frames
                .iter()
                .map(|f| {
                    let mut path = format!("{}[{}]", f.kind, f.index);
                    if f.part != 0 {
                        let _ = write!(path, ".{}", f.part);
                    }
                    path
                })
                .collect(),
            truncated: marker.len() > label.len(),
            ..Default::default()
        }
    }
}

fn short(s: &str) -> &str {
    &s[..s.floor_char_boundary(NAME_BYTES)]
}

impl ModuleDriver {
    /// Enable or disable display-only proof observations. Does not enable the
    /// separate obligation audit mode or change the proof-search configuration.
    pub fn set_proof_diagnostics(&mut self, enabled: bool) {
        self.proof_trace.disabled = !enabled;
        self.proof_trace.failure = None;
    }

    /// Expand diagnostic term-rendering budgets for `--diagnostic-detail full`.
    pub fn set_proof_diagnostic_full(&mut self, full: bool) {
        self.proof_trace.full_detail = full;
    }

    pub fn last_proof_diagnostic(&self) -> Option<&ProofDiagnostic> {
        self.proof_trace.failure.as_ref()
    }

    /// Parallel to emitted_requests(); drained or rolled back with that buffer.
    pub fn emitted_diagnostics(&self) -> &[Option<ProofDiagnostic>] {
        self.emitted_requests.origins()
    }

    /// Move the original requests and their parallel observations together;
    /// no proof state or request text needs to be cloned for diagnostics.
    #[allow(clippy::type_complexity)]
    pub fn drain_emitted_with_origins(
        &mut self,
    ) -> (Vec<(String, EmittedRequest)>, Vec<Option<ProofDiagnostic>>) {
        self.emitted_requests.take_with_origins()
    }

    /// Match the citation lookup, including the internal namespace exclusion.
    pub fn visible_reference_names(&self) -> Vec<String> {
        self.facts
            .keys()
            .filter(|k| !k.starts_with('\0') && !k.is_empty())
            .cloned()
            .collect()
    }

    pub(super) fn capture_failure(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        refs: Option<&[Marker]>,
    ) {
        // The first failure is the innermost active discharge. Preserve it while
        // surrounding proof steps and local scopes unwind.
        if self.proof_trace.enabled() && self.proof_trace.failure.is_none() {
            let mut diag = self.describe_step(marker, ctx, goal, refs);
            if let Some(loc) = self.elab_error_location.borrow().as_ref() {
                diag.location = Some(loc.clone());
            }
            if let Some(prior) = self.elab_prior_binder_location.borrow().as_ref() {
                diag.prior_binder_location = Some(prior.clone());
            }
            if diag.references.iter().any(|m| !self.facts.contains_key(m)) {
                // This is a read-only comparison of canonical terms at the
                // failure site. Do not search under binders or implications.
                // The CLI intersects these names with the restored environment.
                for (name, fact) in self.facts.iter() {
                    if name.is_empty()
                        || name.starts_with('\0')
                        || name.len() > NAME_BYTES
                        || name == marker
                        || diag.references.contains(name)
                    {
                        continue;
                    }
                    let term = fact.term();
                    let exact = term == goal.term();
                    if exact
                        || matches!(term, CanonicalTerm::And(a, b)
                        if a.as_ref() == goal.term() || b.as_ref() == goal.term())
                    {
                        diag.matching_facts.push((name.clone(), exact));
                        if diag.matching_facts.len() == 16 {
                            diag.truncated = true;
                            break;
                        }
                    }
                }
            }
            self.proof_trace.failure = Some(diag);
        }
    }

    pub(super) fn queued_diagnostic(
        &self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        refs: Option<&[Marker]>,
    ) -> ProofDiagnostic {
        let mut diag = if self.emitted_requests.can_record_origin() {
            self.describe_step(marker, ctx, goal, refs)
        } else {
            ProofDiagnostic {
                truncated: true,
                ..self.proof_trace.anchor(marker)
            }
        };
        diag.subgoal = self.emitted_requests.len();
        diag
    }

    pub(super) fn describe_witnesses(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        introductions: &[(ScopedCheckedCore<GlobalId>, ScopedCheckedCore<GlobalId>)],
    ) {
        if self.proof_trace.frames.is_empty() {
            return;
        }
        let mut render = Renderer::new(self, ctx.types().len());
        let mut witnesses = Vec::new();
        for (i, (_, witness)) in introductions.iter().take(4).enumerate() {
            let text = render.term(witness.term()).0;
            witnesses.push(format!("witness {} = {}", i + 1, text));
        }
        let truncated = render.truncated || introductions.len() > 4;
        if let Some(frame) = self.proof_trace.frames.last_mut() {
            frame.witnesses = witnesses;
            frame.witnesses_truncated = truncated;
        }
    }

    fn describe_step(
        &self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        refs: Option<&[Marker]>,
    ) -> ProofDiagnostic {
        let mut diag = self.proof_trace.anchor(marker);
        let refs = refs.unwrap_or_default();
        diag.truncated |= refs.len() > REFERENCES;
        for Marker(name) in refs.iter().take(REFERENCES) {
            // Never expose a shortened marker as a candidate for editing.
            if name.len() > NAME_BYTES || name.starts_with('\0') {
                diag.truncated = true;
            } else {
                diag.references.push(name.clone());
            }
        }
        let mut render = Renderer::new(self, ctx.types().len());
        let (target, relevant) = render.term(goal.term());
        diag.goal = Some(target);
        if let Some(frame) = self.proof_trace.frames.last() {
            diag.bindings.clone_from(&frame.witnesses);
            diag.truncated |= frame.witnesses_truncated;
        }
        self.describe_context(&mut render, ctx, relevant, &mut diag);
        diag.truncated |= render.truncated;
        diag
    }

    fn describe_context(
        &self,
        render: &mut Renderer<'_>,
        ctx: &ProofContext<GlobalId>,
        relevant: u64,
        diag: &mut ProofDiagnostic,
    ) {
        // Only checker-recorded Let positions count as bindings. An arbitrary
        // equality introduced by Assume must remain an ordinary hypothesis.
        let hyps = ctx.hypotheses();
        let mut aliases = BTreeMap::new();
        for pos in self
            .local_def_hyp_positions
            .iter()
            .rev()
            .chain(self.header_let_eq_positions.iter().rev())
            .take(NAMES)
        {
            let Some(index) = hyps.len().checked_sub(1 + *pos) else {
                continue;
            };
            if let CanonicalTerm::Eq(_, left, right) = hyps[index].term() {
                if let CanonicalTerm::Bound(var) = left.as_ref() {
                    aliases.insert(*var, (index, right.as_ref()));
                }
            }
        }
        let mut rendered_aliases = BTreeSet::new();
        let bindings = ctx.types().iter().take(NAMES).enumerate();
        let mut ordered: Vec<_> = bindings.collect();
        ordered.sort_by_key(|(i, _)| relevant & (1u64 << i) == 0);
        diag.truncated |= ctx.types().len() > CONTEXT_ITEMS;
        for (i, ty) in ordered.into_iter().take(CONTEXT_ITEMS) {
            let mut binding = render.local(i).into_owned();
            if let Some((index, rhs)) = aliases.get(&i) {
                let value = render.term(rhs).0;
                let _ = write!(binding, " = {value}");
                rendered_aliases.insert(*index);
            }
            let _ = write!(binding, " : {}", render_type(ty));
            diag.bindings.push(binding);
        }
        // Nearest facts mentioning the target's variables rank first. A hard
        // window keeps latency independent of long proof histories.
        let mut facts = Vec::new();
        for (ix, h) in hyps.iter().take(NAMES).enumerate() {
            if !rendered_aliases.contains(&ix) {
                let (term, used) = render.term(h.term());
                facts.push((used & relevant == 0, term));
            }
        }
        diag.truncated |= facts.len() > CONTEXT_ITEMS || hyps.len() > NAMES;
        facts.sort_by_key(|(unrelated, _)| *unrelated);
        diag.hypotheses = facts
            .into_iter()
            .take(CONTEXT_ITEMS)
            .map(|(_, term)| term)
            .collect();
    }

    /// Resolve a failed rule's *derivation* back to its cited import or
    /// actual local hypothesis. Search splits conjunctions and inserts
    /// structural views, so a position in its sources vector is not a label.
    pub(super) fn explain_obvious(
        &mut self,
        trace: crate::obvious::observations::RuleTrace,
        refs: &[Marker],
        views: &[(String, FrozenCheckedCore<GlobalId>)],
        stats: crate::obvious::ObviousStatistics,
        error: &ObviousError,
    ) {
        use crate::obvious::observations::Cause;
        let Some(mut diag) = self.proof_trace.failure.take() else {
            return;
        };
        diag.obvious_failure = Some(error.clone());
        let budget = ObviousBudget::default();
        diag.limits = vec![
            LimitCounter {
                label: "focused work",
                used: stats.focused_work_consumed as u64,
                limit: budget.focused_work_limit as u64,
            },
            LimitCounter {
                label: "refutation work",
                used: stats.refutation_work_consumed as u64,
                limit: budget.refutation_work_limit as u64,
            },
            LimitCounter {
                label: "conversion work",
                used: stats.conversion_work_consumed,
                limit: budget.conversion_pool.amount(),
            },
            LimitCounter {
                label: "branch nodes",
                used: stats.branch_nodes_created as u64,
                limit: budget.branch_node_limit as u64,
            },
            LimitCounter {
                label: "rule instances",
                used: stats.rule_instances_admitted as u64,
                limit: budget.rule_instance_limit as u64,
            },
        ];
        diag.truncated |= trace.truncated;
        for attempt in trace.attempts {
            let mut render = Renderer::new(self, attempt.goal.context().len());
            let (imports, locals) = attempt
                .source
                .derivation()
                .used_imports_and_external_hypotheses();
            let source = match (imports.first(), locals.first()) {
                (Some(id), None) => trace
                    .imports
                    .iter()
                    .find(|(ix, _)| ix == id)
                    .and_then(|(_, pos)| {
                        if *pos < refs.len() {
                            Some(short(&refs[*pos].0).to_owned())
                        } else {
                            views
                                .get(pos - refs.len())
                                .map(|(name, _)| format!("derived view {}", short(name)))
                        }
                    })
                    .unwrap_or_else(|| format!("import #{}", id.0)),
                _ => format!(
                    "local rule {}",
                    render.term(attempt.source.statement().term()).0
                ),
            };
            let mut line = format!(
                "{source} ({}) for {}",
                attempt.direction,
                render.term(attempt.goal.term()).0
            );
            for (slot, value) in attempt.substitution.iter().enumerate() {
                if let Some(term) = value {
                    let _ = write!(line, ", #{slot} := {}", render.term(term).0);
                }
            }
            match attempt.cause {
                Cause::Unproved { index, premise } => {
                    let term = render.term(&premise).0;
                    let item = (source.clone(), index + 1, term.clone());
                    if !diag.unproved_premises.contains(&item) {
                        diag.unproved_premises.push(item);
                    }
                    let _ = write!(
                        line,
                        " — premise {} not established in this branch: {}",
                        index + 1,
                        term
                    );
                }
                Cause::Unresolved { slot, expected } => {
                    let _ = write!(line, " — unresolved parameter #{slot}");
                    if let Some(name) = self
                        .proof_trace
                        .parameter_names
                        .get(&source)
                        .and_then(|names| names.get(slot))
                    {
                        let _ = write!(line, " {name}");
                    }
                    let _ = write!(line, " ({})", render_type(&expected));
                }
            }
            diag.truncated |= render.truncated;
            if !diag.matches.contains(&line) {
                diag.matches.push(line);
            }
        }
        self.proof_trace.failure = Some(diag);
    }
}
