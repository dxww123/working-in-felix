//! Emit unresolved diagnostics only after local proof and solver search.
use super::*;

impl ModuleDriver {
    pub(super) fn pending_auto_diagnostic(
        &mut self,
        pending: PendingAuto<'_, '_>,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let PendingAuto {
            marker,
            ctx,
            goal,
            opts,
            origin: effective_origin_owned,
            projection,
            mut premises,
            direct_count,
        } = pending;
        let AutoDischargeOptions {
            refs,
            include_classifications,
            excluded_premises,
            fallback_reason,
            ..
        } = opts;
        let Projection {
            raw_unique_hyps,
            raw_fof_hyps,
            binder_types_outer_first,
            explicit_auto_route_sensitive,
            route_binders_fof,
            problem_has_ho,
        } = projection;
        // Pending diagnostic tasks retain their full submitted context. Solved
        // tasks above record only the imported facts used by their derivation.
        for premise in &premises {
            if matches!(premise.origin, Origin::Imported) {
                self.note_premise_used(&premise.name, &premise.fact);
            }
        }
        let fallback = premises.split_off(direct_count);
        let mut premises: Vec<_> = premises.into_iter().map(Premise::into_diagnostic).collect();
        // 2. Collect deduplicated local hypotheses and Skolemized binder types for TPTP.
        let binders_fof = route_binders_fof;
        // Lower `lhs = Sep/Repl(...)` local hypotheses to FOF ONLY for non-route-sensitive
        // queries (bare `by \auto` / internal obligations) when EVERY local hypothesis lowers
        // cleanly to FOF. Explicit `by \auto{refs}` uses raw `FirstOrderLocals` projection
        // (`Declaration.hs:5216-5246`, `R15-G6-P1-2`).
        let mut owned_hyps: Vec<ScopedCheckedCore<GlobalId>> =
            Vec::with_capacity(raw_unique_hyps.len());
        let mut hyps_have_non_fof = false;
        let mut lowered_any_sep_repl = false;
        let all_hyps_lowerable_to_pure_fof = !problem_has_ho
            && if explicit_auto_route_sensitive {
                for hyp in &raw_fof_hyps {
                    if !owned_hyps.iter().any(|h| h.term() == hyp.term()) {
                        owned_hyps.push((*hyp).clone());
                    }
                }
                true
            } else {
                let mut trial: Vec<ScopedCheckedCore<GlobalId>> =
                    Vec::with_capacity(raw_unique_hyps.len());
                let mut ok = true;
                for hyp in &raw_unique_hyps {
                    // Skip redundant `v = Repl(Sep(D, λx. ∃y. R), λx. Select(λy. R))` equality when
                    // its kernel-replayed pure-FOF membership biconditional `∀w. (w ∈ v) = (∃x. x ∈ D ∧ R)`
                    // is already present in `raw_unique_hyps` (preventing `Select` from polluting FOF).
                    if let CanonicalTerm::Eq(CoreType::Set, lhs_eq, rhs_eq) = hyp.term() {
                        if crate::set_construction::decompose_relational_replacement(rhs_eq).is_some()
                        && raw_unique_hyps.iter().any(|other| {
                            crate::tptp::term_is_fof_compatible(&self.closure, other.term())
                                && matches!(
                                    other.term(),
                                    CanonicalTerm::Forall(CoreType::Set, body)
                                    if matches!(
                                        body.as_ref(),
                                        CanonicalTerm::Eq(CoreType::Prop, l_mem, _)
                                        if matches!(
                                            l_mem.as_ref(),
                                            CanonicalTerm::App(mem_w, target_set)
                                            if matches!(
                                                mem_w.as_ref(),
                                                CanonicalTerm::App(m_intr, w_b0)
                                                if **m_intr == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                                                    && **w_b0 == CanonicalTerm::Bound(0)
                                            ) && **target_set == felix_core::shift_canonical(1, 0, lhs_eq)
                                        )
                                    )
                                )
                        })
                    {
                        continue;
                    }
                    }
                    let mut lowered = Vec::new();
                    if lower_sep_repl_hyp_to_fof(ctx, hyp.term(), &mut lowered)
                        && !lowered.is_empty()
                        && lowered
                            .iter()
                            .all(|lh| crate::tptp::term_is_fof_compatible(&self.closure, lh.term()))
                    {
                        lowered_any_sep_repl = true;
                        for lh in lowered {
                            if !trial.iter().any(|h| h.term() == lh.term()) {
                                trial.push(lh);
                            }
                        }
                    } else if crate::tptp::term_is_fof_compatible(&self.closure, hyp.term()) {
                        if !trial.iter().any(|h| h.term() == hyp.term()) {
                            trial.push((*hyp).clone());
                        }
                    } else if include_classifications {
                        // Haskell `internalVampirePremisePolicy = (VampireEligiblePremises,
                        // VampireFirstOrderLocalProjection)` (`Declaration.hs:4743-4747`,
                        // `R15-G6-P1-3`): drop non-FOF local hypotheses on FOF-routed internal
                        // compiler obligations instead of promoting to TH0.
                        continue;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    owned_hyps = trial;
                }
                ok
            };
        if !all_hyps_lowerable_to_pure_fof {
            lowered_any_sep_repl = false;
            for hyp in &raw_unique_hyps {
                if !crate::tptp::term_is_fof_compatible(&self.closure, hyp.term()) {
                    hyps_have_non_fof = true;
                }
                if !owned_hyps.iter().any(|h| h.term() == hyp.term()) {
                    owned_hyps.push((*hyp).clone());
                }
            }
        }
        // Snapshot un-stripped premises before FOF filtering so bare `by \auto` can attach
        // a verbatim `VampireCompleteLocalContext` TH0 fallback whenever `lower_sep_repl_hyp_to_fof`
        // weakened `v = Sep(...)` / `w = Sep(...)` equalities (`R16-G6-P1-2`).
        let complete_local_premises_for_auto_fb =
            if !include_classifications && refs.is_none() && lowered_any_sep_repl {
                Some(premises.clone())
            } else {
                None
            };
        // When `include_classifications` is enabled (internal compiler obligations such as
        // `ByCase`/`Inductive`/`ReplacePred`, matching Haskell `VampireEligiblePremises`),
        // auto-inject `SetExtensionality` when a set equality matches a membership biconditional.
        // User `by \auto` and `by \auto{refs}` (`!include_classifications`) MUST NOT inject
        // uncited `SetExtensionality` (`R14-G6-P1-2`, `Foundation.hs:564-594`).
        if include_classifications {
            if let Some((goal_depth, goal_l, goal_r)) = goal_set_eq_sides(goal.term()) {
                let matches_goal_set = |term: &CanonicalTerm<GlobalId>| {
                    membership_iff_target_matches(term, goal_depth, goal_l, goal_r)
                };
                if premises.iter().any(|(_, f)| matches_goal_set(f.term()))
                    || owned_hyps.iter().any(|h| matches_goal_set(h.term()))
                {
                    let set_ext_ax = self
                        .foundation
                        .axiom_frozen(FoundationAxiomTag::SetExtensionality)
                        .eliminate_void::<GlobalId>();
                    if !premises.iter().any(|(_, f)| f.term() == set_ext_ax.term()) {
                        premises.push((
                            crate::tptp::aux_foundation_name(FoundationAxiomTag::SetExtensionality),
                            set_ext_ax,
                        ));
                    }
                }
            }
        }
        if !problem_has_ho && !hyps_have_non_fof {
            premises.retain(|(name, f)| {
                !matches!(
                    crate::tptp::parse_aux_foundation_tag(name),
                    Some(
                        FoundationAxiomTag::SeparationCharacteristic
                            | FoundationAxiomTag::ReplacementCharacteristic
                    )
                ) && !crate::tptp::is_aux_selection_name(name)
                    && crate::tptp::term_is_fof_compatible(&self.closure, f.term())
            });
        }
        let unique_hyps: Vec<&ScopedCheckedCore<GlobalId>> = owned_hyps.iter().collect();

        // Preserve indirect proof scope in the diagnostic TPTP projection.
        let task_mode = if self.in_contradiction_scope || *goal.term() == CanonicalTerm::Falsum {
            VampireTaskMode::Contradiction
        } else {
            VampireTaskMode::Theorem
        };
        // At most enriched + focused + minimal, or enriched + one fallback.
        // Each bounded serializer emits at most two tiers (FOF and TH0).
        // Never wait for credit with assembled text still on the stack.
        const MAX_REQUEST_BYTES: usize = 3 * 2 * crate::tptp::MAX_TPTP_PROBLEM_BYTES;
        let slot = self.emitted_requests.begin(MAX_REQUEST_BYTES)?;
        let enriched_req = crate::tptp::try_emit_scoped_tptp_problem_with_options(
            &self.closure,
            &binder_types_outer_first,
            &unique_hyps,
            &premises,
            goal,
            task_mode,
            include_classifications,
        )
        .map_err(CheckingError::ProofStepMismatch)?;
        if self.record_obligations {
            let dial_tag = match enriched_req.dialect {
                felix_provers::VerificationDialect::Fof => "FOF",
                felix_provers::VerificationDialect::Th0 => "TH0",
            };
            self.bump_step_count(format!("tptp:{effective_origin_owned}:{dial_tag}"));
            self.recorded_obligations.push(RecordedObligation {
                marker: marker.to_string(),
                origin: effective_origin_owned.clone(),
                fallback_reason: fallback_reason.map(str::to_string),
                dialect: enriched_req.dialect,
                mode: task_mode,
                ambient_types: binder_types_outer_first.clone(),
                local_premises: unique_hyps.iter().map(|h| h.term().clone()).collect(),
                goal: goal.term().clone(),
            });
        }
        // Two-tier sound premise strategy: when explicit `refs` are given and the enriched
        // premise list pulled in many auxiliary struct/view/classification axioms (or dead
        // definitional local binders like an outer `Let D = Sep(...)` can be pruned), try the
        // minimal premise set first. Fall back to `enriched_req` and its TH0 variant
        // when the proof needs an auxiliary view or classification.
        let req = if let Some(ref_markers) = refs {
            let pruned_min_hyps =
                prune_dead_non_fof_definitional_binders(&self.closure, goal.term(), &unique_hyps);
            let hyps_pruned = pruned_min_hyps.len() < unique_hyps.len();
            let min_hyps_have_non_fof = pruned_min_hyps
                .iter()
                .any(|h| !crate::tptp::term_is_fof_compatible(&self.closure, h.term()));
            let mut min_prems = self.collect_minimal_atp_premises(
                ref_markers,
                std::iter::once(goal.term()).chain(pruned_min_hyps.iter().map(|h| h.term())),
                excluded_premises,
                !problem_has_ho && !min_hyps_have_non_fof,
            );
            // Match Haskell `Proof.hs:2681, 7713` (`auxiliaryTags = []`) on explicit-ref TH0
            // primary queries: strip unrequested intrinsic `aux_foundation_*` axioms (such as
            // higher-order `flx_sep` / `flx_repl` / `flx_opair` / `flx_empty` triggered by
            // unrelated local hypotheses) so Vampire's TH0 CASC portfolio is not drowned in
            // higher-order superposition noise. Full `enriched_req` remains attached as fallback.
            if enriched_req.dialect == felix_provers::VerificationDialect::Th0 {
                min_prems.retain(|(name, _)| !crate::tptp::is_aux_foundation_name(name));
            }
            // Record safety and provenance for every focused premise.
            for (pname, pfact) in &min_prems {
                self.note_premise_used(pname, pfact);
            }
            // Give the focused local projection a short speculative attempt.
            // The complete projection decides the outcome after a failed attempt
            // because a proof can need active hypotheses outside the goal's signature.
            let focused_eq_req = if binders_fof && !problem_has_ho {
                self.try_build_focused_eq_minimal_request(
                    ctx,
                    &binder_types_outer_first,
                    &pruned_min_hyps,
                    &min_prems,
                    goal,
                    task_mode,
                )
                .or_else(|| {
                    self.try_build_focused_global_minimal_request(
                        &binder_types_outer_first,
                        &pruned_min_hyps,
                        &min_prems,
                        goal,
                        task_mode,
                    )
                })
            } else {
                None
            };
            let fallback_tail = if let Some(mut focused) = focused_eq_req {
                if focused.problem_text != enriched_req.problem_text {
                    focused.fallback = Some(
                        felix_provers::VerificationFallback::after_quick_attempt(enriched_req),
                    );
                    focused
                } else {
                    enriched_req
                }
            } else {
                enriched_req
            };
            let trigger_min = hyps_pruned
                || if fallback_tail.dialect == felix_provers::VerificationDialect::Th0 {
                    min_prems.len() < premises.len()
                } else {
                    premises.len() >= min_prems.len() + 4
                        || (min_prems.len() < premises.len()
                            && self.has_set_extensionality(&premises)
                            && premises.iter().any(|(n, _)| {
                                matches!(
                                    crate::tptp::parse_aux_foundation_tag(n),
                                    Some(
                                        FoundationAxiomTag::PairSetCharacteristic
                                            | FoundationAxiomTag::FamilyUnionCharacteristic
                                    )
                                )
                            }))
                };
            if trigger_min {
                let mut min_req = crate::tptp::try_emit_scoped_tptp_problem_with_options(
                    &self.closure,
                    &binder_types_outer_first,
                    &pruned_min_hyps,
                    &min_prems,
                    goal,
                    task_mode,
                    include_classifications,
                )
                .map_err(CheckingError::ProofStepMismatch)?;
                // Keep the minimal primary tier first before falling back to `fallback_tail`,
                // preserving any existing TH0 fallback already attached to `min_req`.
                if (min_req.dialect == felix_provers::VerificationDialect::Fof
                    || min_req.dialect == fallback_tail.dialect)
                    && min_req.problem_text != fallback_tail.problem_text
                {
                    let mut mtail = &mut min_req;
                    while let Some(ref mut next) = mtail.fallback {
                        mtail = next;
                    }
                    mtail.fallback = Some(fallback_tail.into());
                    min_req
                } else {
                    fallback_tail
                }
            } else {
                fallback_tail
            }
        } else if include_classifications {
            // Unified Haskell `internalVampirePremisePolicy` (`VampireEligiblePremises`,
            // `VampireFirstOrderLocalProjection`, `Declaration.hs:4743-4747, 5324-5345`):
            // keep the lean local + direct-definition primary request first so trivial
            // internal obligations (e.g. `ByCase` `x ∈ {a, b} ⊢ x = a ∨ x = b`) solve in
            // milliseconds, and attach visible FOF-compatible eligible lemmas (including
            // 0-premise and multi-hop reachable lemmas) as a sound fallback tier.
            if fallback.is_empty() {
                enriched_req
            } else {
                let mut fb_premises = premises.clone();
                for premise in fallback {
                    if (!problem_has_ho && !hyps_have_non_fof)
                        && matches!(
                            premise.origin,
                            Origin::Foundation(
                                FoundationAxiomTag::SeparationCharacteristic
                                    | FoundationAxiomTag::ReplacementCharacteristic
                            )
                        )
                    {
                        continue;
                    }
                    if !fb_premises
                        .iter()
                        .any(|(_, f)| f.term() == premise.fact.term())
                    {
                        fb_premises.push(premise.into_diagnostic());
                    }
                }
                let mut req = enriched_req;
                if let Ok(fb_req) = crate::tptp::try_emit_scoped_tptp_problem_with_options(
                    &self.closure,
                    &binder_types_outer_first,
                    &unique_hyps,
                    &fb_premises,
                    goal,
                    task_mode,
                    true,
                ) {
                    if fb_req.problem_text != req.problem_text {
                        let mut tail = &mut req;
                        while let Some(ref mut next) = tail.fallback {
                            tail = next;
                        }
                        tail.fallback = Some(fb_req.into());
                    }
                }
                req
            }
        } else if let Some(complete_prems) = complete_local_premises_for_auto_fb {
            // Bare `by \auto` (`VampireCompleteLocalContext`, `Declaration.hs:4765-4769`,
            // `R16-G6-P1-2`): keep the fast FOF-lowered primary request and attach the
            // verbatim complete-local TH0 problem as fallback so exact `v = Sep(...)` /
            // `w = Sep(...)` equalities are never lost.
            let mut req = enriched_req;
            if let Ok(th0_req) = crate::tptp::try_emit_scoped_tptp_problem_with_options(
                &self.closure,
                &binder_types_outer_first,
                &raw_unique_hyps,
                &complete_prems,
                goal,
                task_mode,
                false,
            ) {
                if th0_req.problem_text != req.problem_text {
                    let mut tail = &mut req;
                    while let Some(ref mut next) = tail.fallback {
                        tail = next;
                    }
                    tail.fallback = Some(th0_req.into());
                }
            }
            req
        } else {
            enriched_req
        };
        let solver_incomplete = self.proof_trace.last_solver_incomplete.take();
        self.record_pending_tptp(slot, marker, req)?;
        if self.proof_trace.enabled() {
            // Record only committed queue entries, keyed by queue index. RequestBuffer
            // rolls these back together with speculative work.
            let mut origin = self.queued_diagnostic(marker, ctx, goal, refs);
            origin.solver = solver_incomplete;
            self.emitted_requests.annotate_last(origin);
        }
        Self::pending_assumption(ctx, goal, auto_imports)
    }

    fn pending_assumption(
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        // 4. Continue diagnostic elaboration under an explicit temporary
        // assumption. The pending request permanently blocks module publication.
        let mut wrapped = goal.clone();
        for hyp in ctx.hypotheses() {
            wrapped = felix_core::imply_scoped_core(hyp, &wrapped)
                .ok_or_else(|| CheckingError::ProofStepMismatch("non-Prop hypothesis".into()))?;
        }
        let binder_count = ctx.types().len();
        let mut closed_scoped = wrapped;
        for _ in 0..binder_count {
            closed_scoped = felix_core::close_scoped_forall(&closed_scoped)
                .ok_or_else(|| CheckingError::ProofStepMismatch("failed closing forall".into()))?;
        }
        let closed_goal = closed_scoped.close().ok_or(CheckingError::NotClosed)?;

        let ix = felix_kernel::ImportIx(auto_imports.len());
        auto_imports.push(closed_goal.clone());
        let mut proof = felix_kernel::imported_proof(ctx, ix, &closed_goal);
        for idx in (0..binder_count).rev() {
            let var = ctx
                .scoped_term(&CanonicalTerm::Bound(idx))
                .map_err(|e| CheckingError::Elaboration(ElaborationError::CoreCheck(e)))?;
            proof = felix_kernel::forall_elimination_proof(proof, var)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        for hyp_idx in (0..ctx.hypotheses().len()).rev() {
            let hp = hypothesis_proof(ctx, HypothesisIx(hyp_idx))
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            proof = implication_elimination_proof(proof, hp)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        Ok(proof)
    }

    fn record_pending_tptp(
        &mut self,
        slot: requests::Slot,
        marker: &str,
        req: PreparedVerificationRequest,
    ) -> Result<(), CheckingError> {
        let request_id = PreparedRequestId::from_request(&req);
        self.emitted_requests.commit(slot, marker, req)?;
        if let Some(audit) = &mut self.current_proof_requests {
            audit.requests.insert(request_id);
        }
        Ok(())
    }
}
