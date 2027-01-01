//! Automatic proof orchestration. Keep source obligations, solver admission
//! and diagnostic export on separate paths.

use super::solver::{Attempt, Origin, Premise};
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum PremiseMode {
    SolverProbe,
    Normal,
}

mod aliases;
mod cuts;
pub(super) use cuts::PreviousAuto;
mod diagnostic;
mod eligible;
mod local;
mod minimal;
mod selection;
pub(super) use selection::TypingIndex;

/// Projection of the local scope for FOF/TH0 diagnostics and intrinsic
/// premise selection. Solver proofs always see the original proof context.
struct Projection<'ctx> {
    raw_unique_hyps: Vec<&'ctx ScopedCheckedCore<GlobalId>>,
    raw_fof_hyps: Vec<&'ctx ScopedCheckedCore<GlobalId>>,
    binder_types_outer_first: Vec<CoreType>,
    explicit_auto_route_sensitive: bool,
    route_binders_fof: bool,
    problem_has_ho: bool,
}

/// An unresolved obligation awaiting diagnostic export. A pending request
/// carries no authorization to discharge its own goal.
struct PendingAuto<'ctx, 'opts> {
    marker: &'ctx str,
    ctx: &'ctx ProofContext<GlobalId>,
    goal: &'ctx ScopedCheckedCore<GlobalId>,
    opts: AutoDischargeOptions<'opts>,
    origin: String,
    projection: Projection<'ctx>,
    premises: Vec<Premise>,
    direct_count: usize,
}

/// A skipped optional search belongs to one proof step. A source rule that
/// already performed its own Obvious attempt also suppresses retries below it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) enum ObviousStep {
    #[default]
    Start,
    Resume,
    HandledByCaller,
}

/// Structured options replacing long positional boolean parameter lists on
/// scoped automatic discharge (`R12-G7-3`, `R12-G7-14`).
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct AutoDischargeOptions<'a> {
    /// A previous step is available only for adjacent explicit auto statements.
    pub previous: Option<PreviousAuto<'a>>,
    pub cited: Option<&'a std::cell::RefCell<BTreeSet<String>>>,
    pub refs: Option<&'a [felix_syntax::Marker]>,
    pub include_classifications: bool,
    pub expand_hyp_defs: bool,
    pub excluded_premises: &'a [CanonicalTerm<GlobalId>],
    /// Skip the internal `prove_by_notion_auto_import` fast-path when the caller
    /// already exhausted it at equal or greater depth (`R12-G7-3`).
    pub skip_notion: bool,
    pub(super) obvious: ObviousStep,
    /// Origin tag for obligation telemetry.
    pub origin: &'static str,
    /// Optional reason why the preceding kernel engine fell back (for baseline telemetry).
    pub fallback_reason: Option<&'a str>,
}

impl ModuleDriver {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn discharge_scoped_auto_full(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        refs: Option<&[felix_syntax::Marker]>,
        include_classifications: bool,
        expand_hyp_defs: bool,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        self.discharge_scoped_auto_opts(
            marker,
            ctx,
            goal,
            AutoDischargeOptions {
                refs,
                include_classifications,
                expand_hyp_defs,
                ..Default::default()
            },
            auto_imports,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn discharge_scoped_auto_core(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        refs: Option<&[felix_syntax::Marker]>,
        include_classifications: bool,
        expand_hyp_defs: bool,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        self.discharge_scoped_auto_opts(
            marker,
            ctx,
            goal,
            AutoDischargeOptions {
                refs,
                include_classifications,
                expand_hyp_defs,
                excluded_premises,
                ..Default::default()
            },
            auto_imports,
        )
    }

    pub(super) fn discharge_scoped_auto_opts(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        opts: AutoDischargeOptions<'_>,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        // Explicit references never grant the compiler's implicit rule set.
        // Reject the invalid combination before any proof or cache fast path.
        if opts.refs.is_some() && opts.include_classifications {
            return Err(CheckingError::ProofStepMismatch(
                "explicit citations cannot use implicit classifications".into(),
            ));
        }
        let AutoDischargeOptions {
            refs,
            include_classifications,
            expand_hyp_defs,
            origin,
            ..
        } = opts;
        let effective_origin: &str = if !origin.is_empty() {
            origin
        } else if let Some(parent) = self.active_auto_origin.as_deref() {
            parent
        } else if refs.is_some() {
            "AutoRefs"
        } else {
            "AutoNone"
        };
        #[cfg(feature = "workload")]
        let mut step = crate::workload::Step::begin(
            &self.internal_solver,
            self.current_module,
            marker,
            self.last_block_location.as_ref(),
            effective_origin,
            refs,
            || self.proof_trace.anchor(marker),
        );
        let effective_origin_owned = if self.record_obligations {
            effective_origin.to_string()
        } else {
            String::new()
        };
        // Validate explicit citations upfront (matching Haskell `prepareJustification`) so
        // fast-paths never silently accept an unknown or internal `\0`-prefixed reference label.
        if let Some(ref_markers) = refs {
            for m in ref_markers {
                if m.0.starts_with('\0') || !self.facts.contains_key(&m.0) {
                    return Err(CheckingError::UnknownReference(m.0.clone()));
                }
            }
        }
        // A route marker is only a hint. Rebuild the current step's full
        // authorized premise table before testing the next solver witness.
        // A miss leaves both journals untouched and runs the normal sequence.
        if crate::proof_archive::local::try_solver_first() {
            if let Ok((mut premises, _)) =
                self.prepare_auto_premises(ctx, goal, opts, PremiseMode::SolverProbe)
            {
                let direct_count = self.extend_solver_premises(ctx, goal, opts, &mut premises);
                if let Some((proof, engine)) = self.try_auto_solver(
                    ctx,
                    goal,
                    &premises,
                    direct_count,
                    auto_imports,
                    Attempt::CachedOnly,
                    opts,
                )? {
                    if self.record_obligations {
                        self.bump_step_count(format!(
                            "fastpath:{effective_origin_owned}:1c_solver_{engine}"
                        ));
                    }
                    #[cfg(feature = "workload")]
                    step.path("cache");
                    return Ok(proof);
                }
            }
        }
        if let Some(proof) = self.try_local_auto(
            marker,
            ctx,
            goal,
            opts,
            &effective_origin_owned,
            auto_imports,
        )? {
            #[cfg(feature = "workload")]
            step.path("local");
            return Ok(proof);
        }

        #[cfg(feature = "workload")]
        let preparing = std::time::Instant::now();
        let (mut premises, projection) =
            self.prepare_auto_premises(ctx, goal, opts, PremiseMode::Normal)?;
        #[cfg(feature = "workload")]
        step.charge(preparing.elapsed());
        // 1b. Kernel-replayed structure introduction & exact-shape decomposition
        // (matching Haskell `recognizeExactStructurePair` & `analyseStructureResidualization`).
        {
            let prev_origin = if self.record_obligations {
                self.active_auto_origin
                    .replace(format!("StructDecomp({effective_origin_owned})"))
            } else {
                self.active_auto_origin.take()
            };
            let decomp_res = self.try_prove_struct_intro_decomposed(
                marker,
                ctx,
                goal,
                refs,
                include_classifications,
                expand_hyp_defs,
                &premises,
                auto_imports,
            );
            self.active_auto_origin = prev_origin;
            if let Some(p) = decomp_res? {
                if self.record_obligations {
                    self.bump_step_count(format!(
                        "fastpath:{effective_origin_owned}:1b_struct_decomp"
                    ));
                }
                #[cfg(feature = "workload")]
                step.path("structure");
                return Ok(p);
            }
        }

        // 1c. Search is untrusted. Only independently replayed proofs return here.
        // Internal compiler obligations may use the visible, eligible lemma
        // closure. Rebuild it before consulting the proof archive so a valid
        // fallback proof can be replayed without repeating the failed search.
        #[cfg(feature = "workload")]
        let extending = std::time::Instant::now();
        let direct_count = self.extend_solver_premises(ctx, goal, opts, &mut premises);
        #[cfg(feature = "workload")]
        step.charge(extending.elapsed());
        let probing = crate::proof_archive::local::probing();
        let attempt = if probing {
            Attempt::CachedOnly
        } else {
            self.proof_trace.last_solver_incomplete = None;
            Attempt::Search(marker)
        };
        if let Some((p, engine)) = self.try_auto_solver(
            ctx,
            goal,
            &premises,
            direct_count,
            auto_imports,
            attempt,
            opts,
        )? {
            if self.record_obligations {
                self.bump_step_count(format!(
                    "fastpath:{effective_origin_owned}:1c_solver_{engine}"
                ));
            }
            #[cfg(feature = "workload")]
            step.path("solver");
            return Ok(p);
        }

        if probing {
            return Err(crate::proof_archive::local::missing_candidate());
        }
        self.pending_auto_diagnostic(
            PendingAuto {
                marker,
                ctx,
                goal,
                opts,
                origin: effective_origin_owned,
                projection,
                premises,
                direct_count,
            },
            auto_imports,
        )
    }

    fn extend_solver_premises(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        opts: AutoDischargeOptions<'_>,
        premises: &mut Vec<Premise>,
    ) -> usize {
        let direct_count = premises.len();
        if opts.include_classifications && opts.refs.is_none() {
            let extra = self.internal_fallback(ctx, goal, opts.excluded_premises, premises);
            premises.extend(extra);
        }
        direct_count
    }

    #[cfg(test)]
    pub(super) fn discharge_auto(
        &mut self,
        marker: &str,
        goal: &FrozenCheckedCore<GlobalId>,
        refs: Option<&[felix_syntax::Marker]>,
    ) -> Result<(), CheckingError> {
        self.discharge_auto_with_mode(marker, goal, refs, false)
    }

    pub(super) fn discharge_auto_with_mode(
        &mut self,
        marker: &str,
        goal: &FrozenCheckedCore<GlobalId>,
        refs: Option<&[felix_syntax::Marker]>,
        include_classifications: bool,
    ) -> Result<(), CheckingError> {
        self.audit_closed_fact(goal, |driver| {
            driver.discharge_auto_inner(marker, goal, refs, include_classifications)
        })
    }

    pub(super) fn audit_closed_fact<T>(
        &mut self,
        goal: &FrozenCheckedCore<GlobalId>,
        prove: impl FnOnce(&mut Self) -> Result<T, CheckingError>,
    ) -> Result<T, CheckingError> {
        if self.current_proof_requests.is_some() {
            return prove(self);
        }
        // Declaration helpers also publish anonymous closed facts (for example
        // result-phrase classifications). Retain their ATP dependencies so a
        // later source proof using a notion rule inherits the actual requests.
        let mut initial_audit = SourceProofAudit::default();
        let initial_safety = if self.current_module != BUILTIN_MODULE_ID {
            initial_audit
                .requests
                .extend(self.pending_header_provenance.1.iter().copied());
            initial_audit.escapes = self.pending_header_provenance.0.escapes();
            self.pending_header_provenance.0
        } else {
            crate::authority::AuthoritySafety::Clean
        };
        self.current_proof_requests = Some(initial_audit);
        let emitted_start = self.emitted_requests.len();
        let recorded_start = self.recorded_obligations.len();
        let previous_safety = self.current_proof_safety;
        self.current_proof_safety = initial_safety;
        let result = prove(self);
        let mut audit = self
            .current_proof_requests
            .take()
            .expect("declaration audit is active");
        if result.is_ok() {
            audit.published_facts.insert(goal.clone());
            let requests = PreparedRequestSet::from(audit.requests);
            for fact in audit.published_facts {
                self.record_fact_safety(
                    &fact,
                    crate::authority::AuthoritySafety::from_escapes(audit.escapes),
                );
                if !requests.is_empty() {
                    self.requests_by_fact
                        .entry(fact)
                        .or_default()
                        .entry(self.current_module)
                        .or_default()
                        .merge(&requests);
                }
            }
        } else {
            self.emitted_requests.truncate(emitted_start);
            self.recorded_obligations.truncate(recorded_start);
        }
        self.current_proof_safety = previous_safety;
        result
    }

    pub(super) fn discharge_auto_inner(
        &mut self,
        marker: &str,
        goal: &FrozenCheckedCore<GlobalId>,
        refs: Option<&[felix_syntax::Marker]>,
        include_classifications: bool,
    ) -> Result<(), CheckingError> {
        // Peel leading interleaved `Forall` binders and `Imp` antecedents into a scoped
        // `ProofContext` so one-line `Follows by \auto{...}.` proofs get full Haskell
        // Skolemization, structure-intro kernel decomposition, and `replay_closed_derivation`.
        enum PeelStep {
            Forall(CoreType),
            Imp(ScopedCheckedCore<GlobalId>),
        }
        let gt = self.closure.global_typing();
        let mut ctx = ProofContext::root(self.foundation.clone(), gt.clone());
        let mut cur = goal.embed_in_context(CoreContext::empty());
        let mut steps: Vec<PeelStep> = Vec::new();
        loop {
            if let Some((ty, body)) = open_scoped_forall(&cur) {
                ctx = ctx.extend_binder(ty.clone());
                steps.push(PeelStep::Forall(ty));
                cur = body;
            } else if let Some((prem, concl)) = open_scoped_implication(&cur) {
                ctx = ctx.extend_hypothesis(prem.clone());
                steps.push(PeelStep::Imp(prem));
                cur = concl;
            } else {
                break;
            }
        }
        let mut auto_imports = ProofImports::default();
        let mut built = self.discharge_scoped_auto_full(
            marker,
            &ctx,
            &cur,
            refs,
            include_classifications,
            false,
            &mut auto_imports,
        )?;
        // Re-wrap in reverse to reconstruct the closed derivation of `goal`.
        // Note: `forall_introduction_proof` expects the context *before* the binder, so
        // rebuild the prefix contexts cleanly from the peel steps.
        let mut ctx_stack: Vec<ProofContext<GlobalId>> = Vec::with_capacity(steps.len() + 1);
        let mut replay_ctx = ProofContext::root(self.foundation.clone(), gt.clone());
        ctx_stack.push(replay_ctx.clone());
        for step in &steps {
            replay_ctx = match step {
                PeelStep::Forall(ty) => replay_ctx.extend_binder(ty.clone()),
                PeelStep::Imp(prem) => replay_ctx.extend_hypothesis(prem.clone()),
            };
            ctx_stack.push(replay_ctx.clone());
        }
        for (idx, step) in steps.into_iter().enumerate().rev() {
            match step {
                PeelStep::Forall(ty) => {
                    built = forall_introduction_proof(&ctx_stack[idx], ty, built)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                }
                PeelStep::Imp(prem) => {
                    built = implication_introduction_proof(prem, built)
                        .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
                }
            }
        }
        replay_closed_derivation(
            &self.foundation,
            &gt,
            &auto_imports,
            built.derivation(),
            goal,
        )
        .map_err(replay::replay_error)?;
        self.note_used_imports_safety(&auto_imports, built.derivation());
        Ok(())
    }
}
