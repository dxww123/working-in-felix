//! Local proof search before the solver and diagnostic projection.
use super::*;
use crate::proof_archive::local::{record_alternative, try_alternative, Kind};

/// Result of Haskell `Preparation.prepareLocalEvidenceWithDefinitions`
/// (`Preparation.hs:567-577, 714-751`), supporting partial `PreparationConjunction` splits.
enum LocalDefPrepOutcome {
    Closed(BuiltProof<GlobalId>),
    SplitLeftClosed {
        left_pf: BuiltProof<GlobalId>,
        right_goal: ScopedCheckedCore<GlobalId>,
    },
    SplitRightClosed {
        left_goal: ScopedCheckedCore<GlobalId>,
        right_pf: BuiltProof<GlobalId>,
    },
    Unchanged,
}

impl ModuleDriver {
    /// Compiler-generated obligations share a bounded local attempt followed
    /// by the normal auto rules. An isolated local proof uses no imported
    /// facts. Every standalone proof is replayed here before it can be used.
    pub(in crate::declaration) fn discharge_auxiliary(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        auto_imports: &mut ProofImports,
        kind: Kind,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let opts = AutoDischargeOptions {
            include_classifications: true,
            obvious: ObviousStep::HandledByCaller,
            origin: match kind {
                Kind::ByCase => "ByCase",
                Kind::Inductive => "Inductive",
                Kind::ReplacePred => "ReplacePred",
                _ => unreachable!("not an auxiliary source rule"),
            },
            ..Default::default()
        };
        let proof = if let Some(proof) =
            self.try_auto_alternative(marker, ctx, goal, opts, auto_imports, kind)?
        {
            proof
        } else {
            if let Ok(proof) = crate::proof_archive::local::plain(kind, ctx, goal, &[])?.result {
                return Ok(proof);
            }
            record_alternative(kind);
            self.discharge_scoped_auto_opts(marker, ctx, goal, opts, auto_imports)?
        };
        if kind != Kind::ByCase {
            replay::scoped(ctx, auto_imports, &proof, goal)?;
        }
        Ok(proof)
    }

    /// Repeat the same source obligation without the optional Obvious attempt.
    /// All child proofs still need to succeed. Keep the two proof journals,
    /// imports and driver state private until the entire attempt succeeds.
    #[inline(never)]
    fn try_auto_alternative(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        opts: AutoDischargeOptions<'_>,
        auto_imports: &mut ProofImports,
        kind: Kind,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        let mut previous = None;
        let result = try_alternative(kind, || {
            previous = Some((
                self.snapshot_speculative_proof_state(auto_imports.len()),
                opts.cited.map(|cited| (cited, cited.borrow().clone())),
            ));
            let proof = self.discharge_scoped_auto_opts(
                marker,
                ctx,
                goal,
                AutoDischargeOptions {
                    obvious: match opts.obvious {
                        ObviousStep::Start => ObviousStep::Resume,
                        current => current,
                    },
                    ..opts
                },
                auto_imports,
            )?;
            if self.has_pending_obligations() {
                return Err(crate::proof_archive::local::missing_candidate());
            }
            Ok(proof)
        });
        if !matches!(result, Ok(Some(_))) {
            if let Some((snapshot, saved_citations)) = previous {
                self.restore_speculative_proof_state(auto_imports, snapshot);
                if let Some((cited, original)) = saved_citations {
                    cited.replace(original);
                }
            }
        }
        result
    }

    pub(super) fn try_local_auto(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        opts: AutoDischargeOptions<'_>,
        effective_origin_owned: &str,
        auto_imports: &mut ProofImports,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        let AutoDischargeOptions {
            refs,
            include_classifications,
            excluded_premises,
            skip_notion,
            obvious,
            ..
        } = opts;
        let skip_obvious = obvious != ObviousStep::Start;
        // A conjunction's residual side is a distinct obligation. Its own
        // proof or route must be checked even while replaying the parent.
        let opts = AutoDischargeOptions {
            obvious: match obvious {
                ObviousStep::Resume => ObviousStep::Start,
                current => current,
            },
            ..opts
        };
        // 0a. Fast-path: definitional equality conversion or shared 0-ary constant
        // definition equation purely in `felix_kernel` (e.g. `\cardOne = \naturalOne`,
        // both transparently defined as `\suc{\emptyset}`).
        if let CanonicalTerm::Eq(CoreType::Set | CoreType::Prop, lhs, rhs) = goal.term() {
            if lhs != rhs {
                if let Ok(refl) = crate::kernel_helpers::reflexive(ctx, lhs) {
                    if let Ok(conv) = crate::kernel_helpers::convert(ctx, goal.term(), refl) {
                        if self.record_obligations {
                            self.bump_step_count(format!(
                                "fastpath:{effective_origin_owned}:0a_conv"
                            ));
                        }
                        return Ok(Some(conv));
                    }
                }
            }
        }
        // Fast path 0a-2 (`R15-G6-P1-6`, `R16-G6-P1-3`, Haskell `Identity.hs:422-442`
        // `transparentObjectId`): two visible unguarded transparent definitions with identical
        // binder signature and canonical body share one content-addressed `ObjectId` in Haskell
        // regardless of `refs`. Covers equalities AND local-hypothesis reuse via pure
        // `felix_kernel` replay without bypassing `excluded_premises`.
        let alias =
            match self.try_prove_transparent_alias_eq(ctx, goal, excluded_premises, auto_imports) {
                Some(proof) => Some(proof),
                None => self.try_prove_transparent_alias_from_hyp(
                    ctx,
                    goal,
                    excluded_premises,
                    auto_imports,
                )?,
            };
        if let Some(eq_pf) = alias {
            if self.record_obligations {
                self.bump_step_count(format!("fastpath:{effective_origin_owned}:0a_const_eq"));
            }
            return Ok(Some(eq_pf));
        }
        // 0b. Fast-path: bounded kernel-replayed `Notion` proof (only when uncited
        // classifications are allowed, matching Haskell `Proof.hs:8261-8264`, `R13-G6-B34`).
        if !skip_notion && include_classifications {
            if let Some(p) = prove_by_notion_auto_import(
                ctx.global_typing(),
                &self.notions,
                ctx,
                auto_imports,
                goal,
                6,
            ) {
                if self.record_obligations {
                    self.bump_step_count(format!("fastpath:{effective_origin_owned}:0b_notion"));
                }
                return Ok(Some(p));
            }
        }
        // 0c. Fast-path: on bare `\auto` (`refs.is_none()`), close local-context equality /
        // propositional steps purely via `Obvious` in `felix_kernel` (skipped if caller already
        // ran it). Use an empty `NotionRegistry` when `!include_classifications` so bare `by \auto`
        // cannot leak uncited classification rules (`R13-G6-B34`).
        // Use an empty `NotionRegistry` when `!include_classifications` so bare `by \auto`
        // and explicit `by \auto{refs}` never leak uncited classification rules (`R13-G6-B34`).
        let empty_notions = crate::notion::NotionRegistry::default();
        if refs.is_none() {
            if !skip_obvious {
                if let Some(proof) = self.try_auto_alternative(
                    marker,
                    ctx,
                    goal,
                    opts,
                    auto_imports,
                    Kind::AutoLocal,
                )? {
                    return Ok(Some(proof));
                }
                let fast_budget = ObviousBudget {
                    focused_work_limit: 16_000,
                    refutation_work_limit: 16_000,
                    ground_term_limit: 2_048,
                    branch_node_limit: 48,
                    rule_instance_limit: 192,
                    ..ObviousBudget::default()
                };
                if let Ok(p) = crate::proof_archive::local::run(
                    Kind::AutoLocal,
                    ObviousRequest {
                        ctx,
                        imports: &[],
                        definition_map: None,
                        definition_views: &[],
                        local_def_outer_positions: &[],
                        notions: None,
                        auto_imports: None,
                        goal,
                        requirement: ProofRequirement::AnyObviousProof,
                        budget: fast_budget,
                        policy: SearchPolicy::production(),
                        max_depth: 5,
                    },
                    None,
                )?
                .result
                {
                    if self.record_obligations {
                        self.bump_step_count(format!(
                            "fastpath:{effective_origin_owned}:0c_obvious"
                        ));
                    }
                    return Ok(Some(p));
                }
                record_alternative(Kind::AutoLocal);
            }
            let step_notions = if include_classifications {
                &self.notions
            } else {
                &empty_notions
            };
            if matches!(
                goal.term(),
                CanonicalTerm::Exists(CoreType::Set, _) | CanonicalTerm::And(_, _)
            ) {
                if let Some(p) = try_prove_local_exists(ctx, goal, step_notions, auto_imports) {
                    if self.record_obligations {
                        self.bump_step_count(format!(
                            "fastpath:{effective_origin_owned}:0c_exists"
                        ));
                    }
                    return Ok(Some(p));
                }
            }
            if matches!(
                goal.term(),
                CanonicalTerm::Forall(CoreType::Set, _) | CanonicalTerm::Imp(_, _)
            ) {
                if let Some(p) =
                    prove_opened_quant_imp_premise(ctx, goal, step_notions, auto_imports, 0)
                {
                    if self.record_obligations {
                        self.bump_step_count(format!(
                            "fastpath:{effective_origin_owned}:0c_quant_imp"
                        ));
                    }
                    return Ok(Some(p));
                }
            }
        }
        // 0d. Fast-path: Haskell `Preparation.prepareSelectedImport` (`Proof.hs:7589-7608`).
        // Match an explicitly cited theorem against `goal` (peeling `Forall`, `Imp`, `And`
        // projections), resolve intermediate `Let` equality/hypothesis variables, and replay
        // the complete derivation inside `felix_kernel`.
        if let Some(ref_markers) = refs {
            let step_notions = if include_classifications {
                &self.notions
            } else {
                &empty_notions
            };
            if let Some(p) = self.try_prove_by_selected_import(
                ctx,
                goal,
                ref_markers,
                excluded_premises,
                step_notions,
                auto_imports,
            ) {
                if self.record_obligations {
                    self.bump_step_count(format!("fastpath:{effective_origin_owned}:0d_selected"));
                }
                return Ok(Some(p));
            }
        }
        // 0d-struct. Haskell `Proof.hs:7465-7478` (`prepareOrdinaryDischarge`):
        // Flattened structure predicates no longer mention parent predicate names.
        // For `(DirectProof, Nothing, PreparedAuto (Just refs))` targeting a visible
        // structure predicate application, try bounded definition-aware `Obvious` on
        // the exact cited premises + direct-parent structure views + canonical definition
        // closure before local definition preparation. Keep this attempt bounded
        // so structure decomposition and the solver can handle harder introductions.
        if !self.in_contradiction_scope
            && !skip_obvious
            && self.active_auto_origin.is_none()
            && excluded_premises.is_empty()
            && self
                .structures
                .is_visible_structure_predicate_application(goal.term())
        {
            if let Some(ref_markers) = refs {
                let (resolved_refs, cited_struct_views) =
                    self.resolve_cited_struct_views(ref_markers)?;
                if let Some(proof) = self.try_auto_alternative(
                    marker,
                    ctx,
                    goal,
                    opts,
                    auto_imports,
                    Kind::AutoStructure,
                )? {
                    return Ok(Some(proof));
                }
                let saved_auto = auto_imports.len();
                let fast_budget = crate::obvious::ObviousBudget {
                    focused_work_limit: 256_000,
                    refutation_work_limit: 128_000,
                    conversion_pool: felix_kernel::ConversionPool::new(4_000_000),
                    ground_term_limit: 16_384,
                    branch_node_limit: 256,
                    rule_instance_limit: 1_024,
                    fact_domain_limit: 2,
                };
                let report = self.run_cited_obvious_with_resolved(
                    ctx,
                    goal,
                    Kind::AutoStructure,
                    &resolved_refs,
                    &cited_struct_views,
                    fast_budget,
                    auto_imports,
                    None,
                )?;
                if let Ok(p) = report.result {
                    if self.record_obligations {
                        self.bump_step_count(format!(
                            "fastpath:{effective_origin_owned}:0d_struct_obv"
                        ));
                    }
                    return Ok(Some(p));
                }
                auto_imports.truncate(saved_auto);
                record_alternative(Kind::AutoStructure);
            }
        }
        // 0e. Fast-path: Haskell `Preparation.prepareLocalEvidenceWithDefinitions` (`findDefinition` /
        // `positiveView`, `Preparation.hs:567-577, 714-751`, `Proof.hs:7510-7554`):
        // runs for ALL `PreparedAuto` steps (bare `\auto` and `\auto{refs}`) using canonical
        // pointwise predicate definitions on active local hypotheses — passing `step_notions`
        // so uncited classification rules are NEVER consulted when `!include_classifications`.
        // Also implements `PreparationConjunction`: when `goal = A ∧ B` and exactly ONE side
        // closes locally in `felix_kernel`, commits that side and discharges only the single
        // smaller residual goal, retaining the same citation restrictions.
        if !self.in_contradiction_scope && *goal.term() != CanonicalTerm::Falsum {
            let step_notions = if include_classifications {
                &self.notions
            } else {
                &empty_notions
            };
            match self.try_prepare_local_definition_step(
                ctx,
                goal,
                excluded_premises,
                step_notions,
                auto_imports,
            ) {
                LocalDefPrepOutcome::Closed(p) => {
                    if self.record_obligations {
                        self.bump_step_count(format!(
                            "fastpath:{effective_origin_owned}:0e_local_def"
                        ));
                    }
                    return Ok(Some(p));
                }
                LocalDefPrepOutcome::SplitLeftClosed {
                    left_pf,
                    right_goal,
                } => {
                    let right_pf = self.discharge_scoped_auto_opts(
                        marker,
                        ctx,
                        &right_goal,
                        opts,
                        auto_imports,
                    )?;
                    let comb = felix_kernel::conjunction_introduction_proof(left_pf, right_pf)
                        .map_err(|e| {
                            CheckingError::ProofStepMismatch(format!(
                                "local definition split: {e:?}"
                            ))
                        })?;
                    if self.record_obligations {
                        self.bump_step_count(format!(
                            "fastpath:{effective_origin_owned}:0e_conj_split"
                        ));
                    }
                    return Ok(Some(comb));
                }
                LocalDefPrepOutcome::SplitRightClosed {
                    left_goal,
                    right_pf,
                } => {
                    let left_pf = self.discharge_scoped_auto_opts(
                        marker,
                        ctx,
                        &left_goal,
                        opts,
                        auto_imports,
                    )?;
                    let comb = felix_kernel::conjunction_introduction_proof(left_pf, right_pf)
                        .map_err(|e| {
                            CheckingError::ProofStepMismatch(format!(
                                "local definition split: {e:?}"
                            ))
                        })?;
                    if self.record_obligations {
                        self.bump_step_count(format!(
                            "fastpath:{effective_origin_owned}:0e_conj_split"
                        ));
                    }
                    return Ok(Some(comb));
                }
                LocalDefPrepOutcome::Unchanged => {}
            }
        }
        Ok(None)
    }

    /// Haskell `Preparation.prepareSelectedImport` (`Proof.hs:7589-7608`):
    /// match an explicitly cited theorem against `goal` (peeling `Forall`, `Imp`, and
    /// `And` projections), resolve any remaining universal variables from equality
    /// definitions (`X = rhs`) or matching local hypotheses, and replay the entire
    /// elimination proof purely inside `felix_kernel`.
    pub(in crate::declaration) fn try_prove_by_selected_import(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        ref_markers: &[felix_syntax::Marker],
        excluded_premises: &[CanonicalTerm<GlobalId>],
        notions: &crate::notion::NotionRegistry,
        auto_imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        for m in ref_markers {
            let Some(fact) = self.facts.get(&m.0) else {
                continue;
            };
            if excluded_premises.iter().any(|ex| ex == fact.term()) {
                continue;
            }
            if let Some(p) = self.try_apply_selected_fact(
                ctx,
                goal,
                self.selected_fact(&m.0, fact),
                notions,
                auto_imports,
            ) {
                return Some(p);
            }
        }
        if let Some((l_goal, r_goal)) = felix_core::split_scoped_conjunction(goal) {
            let saved_len = auto_imports.len();
            if let Some(p_l) = self.try_prove_by_selected_import(
                ctx,
                &l_goal,
                ref_markers,
                excluded_premises,
                notions,
                auto_imports,
            ) {
                if let Some(p_r) = self.try_prove_by_selected_import(
                    ctx,
                    &r_goal,
                    ref_markers,
                    excluded_premises,
                    notions,
                    auto_imports,
                ) {
                    if let Ok(comb) = felix_kernel::conjunction_introduction_proof(p_l, p_r) {
                        return Some(comb);
                    }
                }
            }
            auto_imports.truncate(saved_len);
        }
        // When `goal` is `∀x_1..x_k. A_1 → ... → (G_1 ∧ G_2)` (or a single-ref `Forall`/`Imp`
        // projection such as `binary_product_implicit_level_set_parametrization`), open the
        // outer `Forall`/`Imp` prefix, discharge the body via `try_prove_by_selected_import`,
        // and re-wrap with `forall_i` / `imp_i` purely inside `felix_kernel`.
        if matches!(
            goal.term(),
            CanonicalTerm::Forall(CoreType::Set, _) | CanonicalTerm::Imp(_, _)
        ) {
            enum OpenStep {
                Forall(CoreType),
                Imp(ScopedCheckedCore<GlobalId>),
            }
            let mut open_steps: Vec<OpenStep> = Vec::new();
            let mut ctx_stack: Vec<ProofContext<GlobalId>> = vec![ctx.clone()];
            let mut cur_ctx = ctx.clone();
            let mut cur_goal = goal.clone();
            while open_steps.len() < 6 {
                if let Some((CoreType::Set, body)) = open_scoped_forall(&cur_goal) {
                    cur_ctx = cur_ctx.extend_binder(CoreType::Set);
                    ctx_stack.push(cur_ctx.clone());
                    open_steps.push(OpenStep::Forall(CoreType::Set));
                    cur_goal = body;
                } else if let Some((ant, concl)) = open_scoped_implication(&cur_goal) {
                    cur_ctx = cur_ctx.extend_hypothesis(ant.clone());
                    ctx_stack.push(cur_ctx.clone());
                    open_steps.push(OpenStep::Imp(ant));
                    cur_goal = concl;
                } else {
                    break;
                }
            }
            if !open_steps.is_empty()
                && (matches!(cur_goal.term(), CanonicalTerm::And(_, _)) || ref_markers.len() == 1)
            {
                let saved_len = auto_imports.len();
                if let Some(body_pf) = self.try_prove_by_selected_import(
                    &cur_ctx,
                    &cur_goal,
                    ref_markers,
                    excluded_premises,
                    notions,
                    auto_imports,
                ) {
                    let mut unwound = Some(body_pf);
                    for (idx, step) in open_steps.into_iter().enumerate().rev() {
                        let Some(cur_pf) = unwound.take() else {
                            break;
                        };
                        let prev_ctx = &ctx_stack[idx];
                        let next = match step {
                            OpenStep::Forall(ty) => forall_introduction_proof(prev_ctx, ty, cur_pf),
                            OpenStep::Imp(ant) => implication_introduction_proof(ant, cur_pf),
                        };
                        match next {
                            Ok(p) => unwound = Some(p),
                            Err(_) => break,
                        }
                    }
                    if let Some(final_pf) = unwound {
                        return Some(final_pf);
                    }
                }
                auto_imports.truncate(saved_len);
            }
        }
        None
    }

    pub(in crate::declaration) fn try_apply_selected_fact(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        fact: SelectedFact<'_>,
        notions: &crate::notion::NotionRegistry,
        auto_imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        let mut local_conjuncts: Vec<(usize, Vec<bool>, &CanonicalTerm<GlobalId>)> = Vec::new();
        for (hi, h) in ctx.hypotheses().iter().enumerate() {
            let mut path = Vec::new();
            collect_selected_conjuncts(hi, h.term(), &mut path, &mut local_conjuncts);
        }
        let local_set_eqs = extract_local_set_eqs(&local_conjuncts);
        let allow_iff = {
            let mut cur = fact.fact.term();
            while let CanonicalTerm::Forall(_, b) = cur {
                cur = b;
            }
            if let CanonicalTerm::Eq(CoreType::Prop, lhs, _) = cur {
                if let CanonicalTerm::Global(gid) = lhs.application_spine().0 {
                    !self.struct_ext_laws.contains_key(gid)
                } else {
                    true
                }
            } else {
                true
            }
        };
        let mut steps = Vec::new();
        let mut work = 512usize;
        visit_selected_rule(
            ctx,
            goal,
            fact,
            fact.fact.term(),
            0,
            allow_iff,
            &mut steps,
            &local_conjuncts,
            &local_set_eqs,
            notions,
            auto_imports,
            &mut work,
        )
    }

    /// Faithfully implements Haskell `Preparation.prepareLocalEvidenceWithDefinitions`
    /// (`findDefinition` / `positiveView`, `Preparation.hs:714-751`) + `prepareAliasEvidence`:
    /// unfolds canonical pointwise predicate definitions (`self.definition_facts`) on active
    /// local hypotheses (lazily — zero kernel work unless a clause matches `goal` modulo
    /// local aliases), then replays the complete derivation purely inside `felix_kernel`.
    fn try_prepare_local_definition_step(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        notions: &crate::notion::NotionRegistry,
        auto_imports: &mut ProofImports,
    ) -> LocalDefPrepOutcome {
        if ctx.hypotheses().is_empty() {
            return LocalDefPrepOutcome::Unchanged;
        }
        let mut local_conjuncts: Vec<(usize, Vec<bool>, &CanonicalTerm<GlobalId>)> = Vec::new();
        for (hi, h) in ctx.hypotheses().iter().enumerate() {
            let mut path = Vec::new();
            collect_selected_conjuncts(hi, h.term(), &mut path, &mut local_conjuncts);
        }
        let local_set_eqs = extract_local_set_eqs(&local_conjuncts);
        if let Some((l_goal, r_goal)) = felix_core::split_scoped_conjunction(goal) {
            // Fast depth-0 whole-conjunction check (never starves per-conjunct preparation).
            let mut quick_work = 1_024usize;
            if let Some(p) = self.try_prove_local_def_goal_depth(
                ctx,
                goal,
                excluded_premises,
                &local_conjuncts,
                &local_set_eqs,
                notions,
                auto_imports,
                0,
                &mut quick_work,
            ) {
                return LocalDefPrepOutcome::Closed(p);
            }
            let saved_len = auto_imports.len();
            let prove_side = |side: &ScopedCheckedCore<GlobalId>,
                              auto_buf: &mut ProofImports|
             -> Option<BuiltProof<GlobalId>> {
                prove_selected_premise(
                    ctx,
                    side,
                    &local_conjuncts,
                    &local_set_eqs,
                    notions,
                    auto_buf,
                    0,
                )
                .or_else(|| {
                    let mut side_work = 16_384usize;
                    self.try_prove_local_def_goal(
                        ctx,
                        side,
                        excluded_premises,
                        &local_conjuncts,
                        &local_set_eqs,
                        notions,
                        auto_buf,
                        &mut side_work,
                    )
                })
            };
            let p_l = prove_side(&l_goal, auto_imports);
            let p_r = prove_side(&r_goal, auto_imports);
            return match (p_l, p_r) {
                (Some(pl), Some(pr)) => {
                    if let Ok(comb) = felix_kernel::conjunction_introduction_proof(pl, pr) {
                        LocalDefPrepOutcome::Closed(comb)
                    } else {
                        auto_imports.truncate(saved_len);
                        LocalDefPrepOutcome::Unchanged
                    }
                }
                (Some(left_pf), None) => LocalDefPrepOutcome::SplitLeftClosed {
                    left_pf,
                    right_goal: r_goal,
                },
                (None, Some(right_pf)) => LocalDefPrepOutcome::SplitRightClosed {
                    left_goal: l_goal,
                    right_pf,
                },
                (None, None) => {
                    auto_imports.truncate(saved_len);
                    LocalDefPrepOutcome::Unchanged
                }
            };
        }
        let mut total_work = 16_384usize;
        if let Some(p) = self.try_prove_local_def_goal(
            ctx,
            goal,
            excluded_premises,
            &local_conjuncts,
            &local_set_eqs,
            notions,
            auto_imports,
            &mut total_work,
        ) {
            return LocalDefPrepOutcome::Closed(p);
        }
        LocalDefPrepOutcome::Unchanged
    }

    #[allow(clippy::too_many_arguments)]
    fn try_prove_local_def_goal(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
        local_set_eqs: &[LocalSetEq<'_>],
        notions: &crate::notion::NotionRegistry,
        auto_imports: &mut ProofImports,
        total_work: &mut usize,
    ) -> Option<BuiltProof<GlobalId>> {
        // Breadth-first iterative deepening (`max_depth = 0..=4`, cycle-broken via `active`):
        // direct 1-step conjuncts (`has_frechet_derivative_within -> f(x) ∈ dom(g)`) always hit
        // at depth 0 before deep structure chains (`noun:linear_map -> left_module -> ring`),
        // while 3-4 hop predicate chains (`limit_cardinal -> cardinal -> initial_ordinal -> ordinal`)
        // succeed cleanly within `total_work`.
        for max_depth in 0..=4usize {
            if *total_work == 0 {
                break;
            }
            if let Some(p) = self.try_prove_local_def_goal_depth(
                ctx,
                goal,
                excluded_premises,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                max_depth,
                total_work,
            ) {
                return Some(p);
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn try_prove_local_def_goal_depth(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
        local_set_eqs: &[LocalSetEq<'_>],
        notions: &crate::notion::NotionRegistry,
        auto_imports: &mut ProofImports,
        max_depth: usize,
        total_work: &mut usize,
    ) -> Option<BuiltProof<GlobalId>> {
        for (hi, path, term) in local_conjuncts {
            if *total_work == 0 {
                break;
            }
            let mut active = std::collections::BTreeSet::new();
            let mut chain: Vec<LocalDefExpansion<'_>> = Vec::new();
            if let Some(p) = self.positive_view_prove(
                ctx,
                goal,
                *hi,
                path,
                term,
                &mut active,
                &mut chain,
                0,
                max_depth,
                excluded_premises,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                total_work,
            ) {
                return Some(p);
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::declaration) fn positive_view_prove<'a>(
        &'a self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        hyp_idx: usize,
        hyp_path: &[bool],
        term: &CanonicalTerm<GlobalId>,
        active: &mut std::collections::BTreeSet<GlobalId>,
        chain: &mut Vec<LocalDefExpansion<'a>>,
        depth: usize,
        max_depth: usize,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        local_conjuncts: &[(usize, Vec<bool>, &CanonicalTerm<GlobalId>)],
        local_set_eqs: &[LocalSetEq<'_>],
        notions: &crate::notion::NotionRegistry,
        auto_imports: &mut ProofImports,
        total_work: &mut usize,
    ) -> Option<BuiltProof<GlobalId>> {
        if *total_work == 0 || depth > max_depth {
            return None;
        }
        let (head, args) = term.application_spine();
        let CanonicalTerm::Global(gid) = head else {
            return None;
        };
        if active.contains(gid) {
            return None;
        }
        let (name, def_fact) = self.visible_definition_fact(*gid)?;
        if excluded_premises.iter().any(|ex| ex == def_fact.term()) {
            return None;
        }
        let rhs = extract_pointwise_prop_def(def_fact, *gid, args.len())?;
        // Fast zero-allocation pre-filter: only instantiate `subst_closed_args` when `rhs`
        // (or a bounded nested predicate conjunct inside `rhs`) actually has a clause whose head
        // is structurally compatible with `goal.term()` (modulo active local set equalities).
        let direct_candidate =
            depth == max_depth && def_rhs_has_compatible_clause(rhs, goal.term(), local_set_eqs);
        let nested_candidate = !direct_candidate
            && depth < max_depth
            && rhs_has_compatible_nested_def(
                rhs,
                goal.term(),
                &self.definition_facts,
                active,
                local_set_eqs,
                max_depth - depth,
            );
        if !direct_candidate && !nested_candidate {
            return None;
        }
        let args_owned: Vec<CanonicalTerm<GlobalId>> = args.into_iter().cloned().collect();
        let expanded = subst_closed_args(rhs, args_owned.len(), 0, &args_owned);

        chain.push(LocalDefExpansion {
            source: self.selected_fact(name, def_fact),
            args: args_owned,
            post_proj_path: Vec::new(),
        });
        if direct_candidate {
            let mut steps = Vec::new();
            if let Some(p) = visit_local_def_rule(
                ctx,
                goal,
                hyp_idx,
                hyp_path,
                chain,
                &expanded,
                0,
                &mut steps,
                local_conjuncts,
                local_set_eqs,
                notions,
                auto_imports,
                total_work,
            ) {
                chain.pop();
                return Some(p);
            }
        }

        // Recurse up to `max_depth` hops into positive predicate conjuncts of `expanded`.
        if depth < max_depth && *total_work > 0 {
            active.insert(*gid);
            let mut sub_conjuncts: Vec<(Vec<bool>, &CanonicalTerm<GlobalId>)> = Vec::new();
            let mut cur_path = Vec::new();
            collect_conjunct_paths(&expanded, &mut cur_path, &mut sub_conjuncts);
            for (proj_path, sub_term) in sub_conjuncts {
                if *total_work == 0 {
                    break;
                }
                if let CanonicalTerm::Global(next_gid) = sub_term.application_spine().0 {
                    if !active.contains(next_gid)
                        && self.visible_definition_fact(*next_gid).is_some()
                    {
                        if let Some(last) = chain.last_mut() {
                            last.post_proj_path = proj_path;
                        }
                        if let Some(p) = self.positive_view_prove(
                            ctx,
                            goal,
                            hyp_idx,
                            hyp_path,
                            sub_term,
                            active,
                            chain,
                            depth + 1,
                            max_depth,
                            excluded_premises,
                            local_conjuncts,
                            local_set_eqs,
                            notions,
                            auto_imports,
                            total_work,
                        ) {
                            active.remove(gid);
                            chain.pop();
                            return Some(p);
                        }
                    }
                }
            }
            active.remove(gid);
        }
        chain.pop();
        None
    }
}
