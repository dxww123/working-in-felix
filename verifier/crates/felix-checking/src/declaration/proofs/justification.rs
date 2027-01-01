//! Proof justifications, explicit witnesses and recursive unfolding.

use super::*;
use crate::obvious::observations::RuleTrace;

impl ModuleDriver {
    /// Explicit notion proofs and implicit formation contracts share one
    /// evidence policy, including visible transparent provider equations.
    pub(in crate::declaration) fn prove_notion(
        &self,
        registry: &crate::notion::NotionRegistry,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        let mut positions = self.local_def_hyp_positions.clone();
        positions.extend_from_slice(&self.header_let_eq_positions);
        let limits = crate::notion::FormationSearchLimits::default();
        let mut pool = crate::notion::DEFAULT_FORMATION_PROOF_CONVERSION_POOL;
        crate::notion::prove_by_notion_auto_import_full(
            ctx.global_typing(),
            registry,
            ctx,
            imports,
            goal,
            limits.max_derivation_depth,
            limits,
            &mut pool,
            Some(&positions),
            Some(&|id, arity| self.provider_equations(id, arity)),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn discharge_explicit_witnesses(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        witnesses: &[felix_syntax::TypedExpression],
        just: &Justification,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        if witnesses.is_empty() {
            return Err(CheckingError::ProofStepMismatch(
                "explicit witness discharge requires at least one witness".into(),
            ));
        }
        let mut current = goal.clone();
        let mut introductions: Vec<(ScopedCheckedCore<GlobalId>, ScopedCheckedCore<GlobalId>)> =
            Vec::with_capacity(witnesses.len());
        for (index, expr) in witnesses.iter().enumerate() {
            self.proof_trace.part(index + 1);
            let Some((expected_ty, body)) = felix_core::open_scoped_exists(&current) else {
                return Err(CheckingError::ProofStepMismatch(
                    "explicit witness requires an existential goal".into(),
                ));
            };
            let env = self.elab_env();
            let witness = match expr {
                felix_syntax::TypedExpression::Expr(e) => elaborate_expr_checked_with_env(
                    &self.closure,
                    ctx.global_typing(),
                    scope,
                    e,
                    env,
                ),
                felix_syntax::TypedExpression::Formula(f) => elaborate_stmt_checked_with_env(
                    &self.closure,
                    ctx.global_typing(),
                    scope,
                    &felix_syntax::Stmt::Formula((**f).clone()),
                    env,
                ),
            }
            .map_err(CheckingError::Elaboration)?;
            self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
            if *witness.core_type() != expected_ty {
                return Err(CheckingError::ProofStepMismatch(format!(
                    "explicit witness has type {:?}, expected {:?}",
                    witness.core_type(),
                    expected_ty
                )));
            }
            let residual = felix_core::instantiate_scoped_core(&witness, &body).map_err(|e| {
                CheckingError::ProofStepMismatch(format!("witness instantiation failed: {e:?}"))
            })?;
            let env_after = self.elab_env();
            crate::structure_soundness::check_canonical_structure_soundness(
                &self.closure,
                scope,
                residual.term(),
                env_after,
            )
            .map_err(CheckingError::Elaboration)?;
            introductions.push((body, witness));
            current = residual;
        }
        self.describe_witnesses(ctx, &introductions);
        let mut proof = self.discharge_step(marker, ctx, &current, just, auto_imports)?;
        for (body, witness) in introductions.into_iter().rev() {
            proof = felix_kernel::existential_introduction_proof(ctx, witness, body, proof)
                .map_err(|e| {
                    CheckingError::ProofStepMismatch(format!(
                        "existential witness introduction failed: {e:?}"
                    ))
                })?;
        }
        Ok(proof)
    }

    pub(super) fn discharge_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        just: &Justification,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let result = self.discharge_step_inner(marker, ctx, goal, just, auto_imports);
        if result.is_err() {
            let refs = match just {
                Justification::Auto(Some(ms)) | Justification::ObviousReferences(ms) => {
                    Some(ms.as_slice())
                }
                _ => None,
            };
            self.capture_failure(marker, ctx, goal, refs);
        }
        result
    }

    fn discharge_step_inner(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        just: &Justification,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        match just {
            Justification::Auto(refs) => self.discharge_scoped_auto_opts(
                marker,
                ctx,
                goal,
                crate::declaration::atp::AutoDischargeOptions {
                    refs: refs.as_deref(),
                    include_classifications: false,
                    origin: if refs.is_some() {
                        "AutoRefs"
                    } else {
                        "AutoNone"
                    },
                    ..Default::default()
                },
                auto_imports,
            ),
            Justification::Notion => {
                if let Some(proof) = self.prove_notion(&self.notions, ctx, goal, auto_imports) {
                    self.bump_step_count("kernel:Notion");
                    return Ok(proof);
                }
                Err(CheckingError::ProofStepMismatch(
                    "notion evidence unavailable for goal; prove the missing notion explicitly"
                        .into(),
                ))
            }
            Justification::ObviousReferences(refs) => {
                // Validate all explicit citations & direct-parent structure views upfront
                // (matching Haskell `prepareObviousWith` / `Declaration.hs:3058-3090`)
                // before mutating `auto_imports` or attempting any search.
                let (resolved_refs, cited_struct_views) = self.resolve_cited_struct_views(refs)?;
                let saved_auto_len = auto_imports.len();
                // Fast path (`R13-G7-P2-11`): try cheap O(1) direct selected-import
                // instantiation BEFORE collecting transitive definition closures or
                // running `Obvious` search.
                // Pass an empty `NotionRegistry` so uncited classifications never leak into
                // explicit `by \obv{refs}` (`R14-G4-6`, `R14-G6-P1-1`).
                let empty_notions = crate::notion::NotionRegistry::default();
                if let Some(p) = self.try_prove_by_selected_import(
                    ctx,
                    goal,
                    refs,
                    &[],
                    &empty_notions,
                    auto_imports,
                ) {
                    self.bump_step_count("kernel:ObviousReferences:selected");
                    return Ok(p);
                }
                auto_imports.truncate(saved_auto_len);
                let mut trace = self.proof_trace.enabled().then(RuleTrace::default);
                let report = self.run_cited_obvious_with_resolved(
                    ctx,
                    goal,
                    crate::proof_archive::local::Kind::Cited,
                    &resolved_refs,
                    &cited_struct_views,
                    ObviousBudget::default(),
                    auto_imports,
                    trace.as_mut(),
                )?;
                match report.result {
                    Ok(p) => {
                        self.bump_step_count("kernel:ObviousReferences:obvious");
                        Ok(p)
                    }
                    Err(err) => {
                        auto_imports.truncate(saved_auto_len);
                        // Uniform Haskell `prepareRecursiveScopes` (`Proof.hs:7187-7188, 7348-7359`,
                        // `R14-G6-P1-3`): also try recursive unfolding for `\obv{refs}` without
                        // leaking uncited `self.notions`.
                        if !self.recursive_equation_laws.is_empty() {
                            let mut base_imports =
                                Vec::with_capacity(resolved_refs.len() + cited_struct_views.len());
                            for (name, fact) in resolved_refs.iter().chain(&cited_struct_views) {
                                let ix = auto_imports.intern(self.selected_fact(name, fact));
                                if base_imports.iter().all(|(e, _)| *e != ix) {
                                    base_imports.push((ix, fact.clone()));
                                }
                            }
                            let def_closure = self.collect_canonical_definition_closure(
                                std::iter::once(goal.term())
                                    .chain(ctx.hypotheses().iter().map(|h| h.term()))
                                    .chain(base_imports.iter().map(|(_, f)| f.term())),
                            );
                            if let Some((p, tag)) = self.try_prove_with_recursive_unfolding(
                                ctx,
                                goal,
                                &def_closure,
                                &base_imports,
                                false,
                                auto_imports,
                            ) {
                                self.bump_step_count(if tag == "unfold" {
                                    "kernel:ObviousReferences:rec_unfold"
                                } else {
                                    "kernel:ObviousReferences:rec_obvious"
                                });
                                return Ok(p);
                            }
                            auto_imports.truncate(saved_auto_len);
                        }
                        let s = report.statistics;
                        if let Some(trace) = trace {
                            self.capture_failure(marker, ctx, goal, Some(refs));
                            self.explain_obvious(trace, refs, &cited_struct_views, s, &err);
                        }
                        if err.is_work_exhausted() {
                            return Err(CheckingError::ObviousFailed(err));
                        }
                        let ref_names: Vec<&str> = refs.iter().map(|m| m.0.as_str()).collect();
                        Err(CheckingError::ProofStepMismatch(format!(
                            "obvious inference failed in `{marker}` refs=[{}]: {err}",
                            ref_names.join(",")
                        )))
                    }
                }
            }
            Justification::SetExt => {
                if let Some(p) = self.try_prove_set_ext_in_kernel(ctx, goal, auto_imports) {
                    self.bump_step_count("kernel:SetExt");
                    return Ok(p);
                }
                Err(CheckingError::ProofStepMismatch(
                    "set extensionality requires both directional inclusion hypotheses".into(),
                ))
            }
            Justification::Extensionality => {
                if let Some(p) = self.try_prove_structure_ext_in_kernel(ctx, goal, auto_imports) {
                    self.bump_step_count("kernel:Extensionality");
                    return Ok(p);
                }
                if let Some(p) = self.try_prove_set_ext_in_kernel(ctx, goal, auto_imports) {
                    self.bump_step_count("kernel:Extensionality");
                    return Ok(p);
                }
                Err(CheckingError::ProofStepMismatch(
                    "extensionality requires either exact structure extensionality or directional set inclusion hypotheses".into(),
                ))
            }
            Justification::StructureExt => {
                // Pure kernel-replayed structure extensionality (`KernelRecordExtensionality`):
                // normalizes ONLY via active `Proof::Define` local aliases (never ordinary `Assume`
                // equalities) and NEVER falls back to ATP (`exact-record-extensionality-incomplete.tex`,
                // `exact-record-theorem-equality-no-alias.tex`).
                if let Some(p) = self.try_prove_structure_ext_in_kernel(ctx, goal, auto_imports) {
                    self.bump_step_count("kernel:StructureExt");
                    return Ok(p);
                }
                Err(CheckingError::ProofStepMismatch(
                    "structure extensionality requires active exact shapes and stored projection equalities".into(),
                ))
            }
            Justification::Assumption => {
                // Exact syntactic conjunction projection/introduction matching Haskell
                // `Proof.hs:7221` & `Kernel/Proof.hs:1310-1328` (`R12-G6-21`).
                // Iterative over an explicit heap stack so deep conjunction chains never
                // overflow small stacks (`R13-G4-F7`).
                fn find_convertible_conjunct_proof(
                    ctx: &ProofContext<GlobalId>,
                    hp: BuiltProof<GlobalId>,
                    target: &ScopedCheckedCore<GlobalId>,
                ) -> Option<BuiltProof<GlobalId>> {
                    let mut stack = vec![hp];
                    while let Some(cur_pf) = stack.pop() {
                        if let Ok(conv) =
                            felix_kernel::conversion_proof(ctx, cur_pf.clone(), target.clone())
                        {
                            return Some(conv);
                        }
                        if matches!(cur_pf.statement().term(), CanonicalTerm::And(_, _)) {
                            if let Ok(r) = felix_kernel::conjunction_right_proof(cur_pf.clone()) {
                                stack.push(r);
                            }
                            if let Ok(l) = felix_kernel::conjunction_left_proof(cur_pf) {
                                stack.push(l);
                            }
                        }
                    }
                    None
                }
                fn prove_from_assumption(
                    ctx: &ProofContext<GlobalId>,
                    goal: &ScopedCheckedCore<GlobalId>,
                ) -> Option<BuiltProof<GlobalId>> {
                    enum Work {
                        Prove(ScopedCheckedCore<GlobalId>),
                        Join,
                    }
                    let mut stack = vec![Work::Prove(goal.clone())];
                    let mut proofs: Vec<BuiltProof<GlobalId>> = Vec::new();
                    while let Some(item) = stack.pop() {
                        match item {
                            Work::Prove(cur) => {
                                let mut direct = None;
                                for h_ix in 0..ctx.hypotheses().len() {
                                    let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) else {
                                        continue;
                                    };
                                    if let Some(found) = find_conjunct_proof(hp, cur.term()) {
                                        direct = Some(found);
                                        break;
                                    }
                                }
                                if direct.is_none() {
                                    // Beta/eta kernel conversion parity (`R19-G6-P1-1`,
                                    // Haskell `Proof.hs:7221`, `Kernel/Proof.hs:1302-1346`).
                                    for h_ix in 0..ctx.hypotheses().len() {
                                        let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix))
                                        else {
                                            continue;
                                        };
                                        if let Some(found) =
                                            find_convertible_conjunct_proof(ctx, hp, &cur)
                                        {
                                            direct = Some(found);
                                            break;
                                        }
                                    }
                                }
                                if let Some(found) = direct {
                                    proofs.push(found);
                                } else if let Some((l, r)) =
                                    felix_core::split_scoped_conjunction(&cur)
                                {
                                    stack.push(Work::Join);
                                    stack.push(Work::Prove(r));
                                    stack.push(Work::Prove(l));
                                } else {
                                    return None;
                                }
                            }
                            Work::Join => {
                                let pr = proofs.pop()?;
                                let pl = proofs.pop()?;
                                proofs.push(
                                    felix_kernel::conjunction_introduction_proof(pl, pr).ok()?,
                                );
                            }
                        }
                    }
                    proofs.pop()
                }
                let pf = match prove_from_assumption(ctx, goal) {
                    Some(proof) => proof,
                    None => self
                        .try_prove_transparent_alias_from_hyp(ctx, goal, &[], auto_imports)?
                        .ok_or_else(|| {
                            CheckingError::ProofStepMismatch(
                                "goal is not an active local assumption".into(),
                            )
                        })?,
                };
                self.bump_step_count("kernel:Assumption");
                Ok(pf)
            }
            Justification::Implicit | Justification::Definition => {
                let is_definition = matches!(just, Justification::Definition);
                // Fast-path trivial `Follows.` hits (`⊤`, `t = t`, exact local hypothesis)
                // BEFORE collecting the transitive canonical definition closure (`R14-G7-P1-6`).
                if !is_definition {
                    if *goal.term() == CanonicalTerm::Truth {
                        if let Ok(p) = felix_kernel::truth_introduction_proof(ctx) {
                            self.bump_step_count("kernel:Implicit:obvious");
                            return Ok(p);
                        }
                    }
                    if let Some((_, l, r)) = felix_core::split_scoped_equality(goal) {
                        if l == r {
                            if let Ok(p) = felix_kernel::equality_reflexivity_proof(l) {
                                self.bump_step_count("kernel:Implicit:obvious");
                                return Ok(p);
                            }
                        }
                    }
                    for (h_ix, h) in ctx.hypotheses().iter().enumerate() {
                        if h.term() == goal.term() {
                            if let Ok(p) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
                                self.bump_step_count("kernel:Implicit:obvious");
                                return Ok(p);
                            }
                        }
                    }
                }
                let requirement = if is_definition {
                    ProofRequirement::MustUseCanonicalDefinition
                } else {
                    ProofRequirement::AnyObviousProof
                };
                // Collect the transitive closure of visible canonical definition views
                // reachable from `goal` and local hypotheses (`Proof.hs:7183-7186`,
                // `prepareObviousWith`), kept separate from `imports` and unfolded lazily on
                // demand. Zero silent Vampire ATP fallback!
                let def_closure = self.collect_canonical_definition_closure(
                    std::iter::once(goal.term()).chain(ctx.hypotheses().iter().map(|h| h.term())),
                );
                let saved_len = auto_imports.len();
                let mut trace = self.proof_trace.enabled().then(RuleTrace::default);
                let report = crate::proof_archive::local::run(
                    if is_definition {
                        crate::proof_archive::local::Kind::Definition
                    } else {
                        crate::proof_archive::local::Kind::Implicit
                    },
                    ObviousRequest {
                        ctx,
                        imports: &[],
                        definition_map: (!def_closure.by_head.is_empty())
                            .then_some(&def_closure.by_head),
                        definition_views: &[],
                        local_def_outer_positions: &self.local_def_hyp_positions,
                        notions: None,
                        auto_imports: Some(auto_imports),
                        goal,
                        requirement,
                        budget: ObviousBudget::default(),
                        policy: SearchPolicy::production(),
                        max_depth: 8,
                    },
                    trace.as_mut(),
                )?;
                let obv_stats = report.statistics;
                let obv_err = match report.result {
                    Ok(p) => {
                        self.bump_step_count(if is_definition {
                            "kernel:Definition:obvious_def"
                        } else {
                            "kernel:Implicit:obvious"
                        });
                        return Ok(p);
                    }
                    Err(e) => {
                        auto_imports.truncate(saved_len);
                        e
                    }
                };
                // Haskell `Proof.hs:7322-7324`, `Driver.hs:6944-6965` (`R14-G6-P1-5`):
                // `Block::Abbreviation` expands transparently and never supplies canonical
                // definition evidence for `by definition` (no inline-abbreviation fallback).
                // Recursive equation unfolding (`Proof.hs:7348-7359`, `R14-G6-P1-3`):
                // shared across `Implicit`, `Definition`, and `ObviousReferences`, seeding from
                // `def_closure.all_views`, without leaking global `self.notions`, and requiring
                // genuine use of at least one recursive equation law (or local definition).
                if !self.recursive_equation_laws.is_empty() {
                    if let Some((p, tag)) = self.try_prove_with_recursive_unfolding(
                        ctx,
                        goal,
                        &def_closure,
                        &[],
                        is_definition,
                        auto_imports,
                    ) {
                        self.bump_step_count(match (is_definition, tag) {
                            (true, "unfold") => "kernel:Definition:rec_unfold",
                            (true, _) => "kernel:Definition:rec_obvious",
                            (false, "unfold") => "kernel:Implicit:rec_unfold",
                            (false, _) => "kernel:Implicit:rec_obvious",
                        });
                        return Ok(p);
                    }
                }
                if let Some(trace) = trace {
                    self.capture_failure(marker, ctx, goal, None);
                    self.explain_obvious(trace, &[], &[], obv_stats, &obv_err);
                }
                if obv_err.is_work_exhausted() {
                    return Err(CheckingError::ObviousFailed(obv_err));
                }
                if is_definition && obv_err == ObviousError::CanonicalDefinitionEvidenceRequired {
                    Err(CheckingError::ProofStepMismatch(
                        "by definition requires canonical definition evidence".into(),
                    ))
                } else if is_definition {
                    Err(CheckingError::ProofStepMismatch(format!(
                        "by definition failed in `{marker}`: {obv_err}"
                    )))
                } else {
                    Err(CheckingError::ProofStepMismatch(format!(
                        "obvious inference failed in `{marker}`: {obv_err}"
                    )))
                }
            }
        }
    }

    /// Uniform recursive equation unfolding shared by `Implicit`, `Definition`, and
    /// `ObviousReferences` (`Proof.hs:7187-7188, 7348-7359`, `R14-G6-P1-3`):
    /// - Seeds transitive reachability from `goal`, `ctx.hypotheses()`, `base_imports`, and
    ///   `def_closure.all_views` (`resolveCanonicalDefinitionClosure`).
    /// - Never injects uncited global `self.notions` into `obvious_prove_detailed` (notion
    ///   lookup stays strictly scoped inside `prove_by_recursive_unfolding` for discharging
    ///   constructor premise guards of an instantiated recursive equation law).
    /// - Always verifies that at least one recursive equation law (not merely an unused
    ///   `f(0) = f(0)` hypothesis or carrier classification) was actually used!
    fn try_prove_with_recursive_unfolding(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        def_closure: &CanonicalDefinitionClosure,
        base_imports: &[(felix_kernel::ImportIx, FrozenCheckedCore<GlobalId>)],
        is_definition: bool,
        auto_imports: &mut ProofImports,
    ) -> Option<(BuiltProof<GlobalId>, &'static str)> {
        let saved_rec_len = auto_imports.len();
        let mut rec_queue = Vec::new();
        collect_global_ids(goal.term(), &mut rec_queue);
        for h in ctx.hypotheses() {
            collect_global_ids(h.term(), &mut rec_queue);
        }
        for (_, f) in base_imports {
            collect_global_ids(f.term(), &mut rec_queue);
        }
        for (_, f) in &def_closure.all_views {
            collect_global_ids(f.term(), &mut rec_queue);
        }
        let mut seen_rec = std::collections::BTreeSet::new();
        let mut rec_imports: Vec<(felix_kernel::ImportIx, FrozenCheckedCore<GlobalId>)> =
            base_imports.to_vec();
        let mut rec_law_ixs = std::collections::BTreeSet::new();
        let mut guard_only_imports: Vec<(felix_kernel::ImportIx, FrozenCheckedCore<GlobalId>)> =
            Vec::new();
        while let Some(gid) = rec_queue.pop() {
            if !seen_rec.insert(gid) {
                continue;
            }
            if let Some(laws) = self.visible_recursive_laws(gid) {
                for (name, fact) in laws {
                    collect_global_ids(fact.term(), &mut rec_queue);
                    let ix = auto_imports.intern(self.selected_fact(name, fact));
                    rec_law_ixs.insert(ix);
                    if rec_imports.iter().all(|(e, _)| *e != ix) {
                        rec_imports.push((ix, fact.clone()));
                    }
                }
                if let Some(carrier_gid) = self.recursive_datatype_carriers.get(&gid) {
                    if let Some(desc) = self.datatypes.get(carrier_gid) {
                        for intro_name in &desc.intro_law_names {
                            if let Some(intro_fact) = self.facts.get(intro_name) {
                                let ix =
                                    auto_imports.intern(self.selected_fact(intro_name, intro_fact));
                                if rec_imports.iter().all(|(e, _)| *e != ix)
                                    && guard_only_imports.iter().all(|(e, _)| *e != ix)
                                {
                                    guard_only_imports.push((ix, intro_fact.clone()));
                                }
                            }
                        }
                    }
                }
            }
        }
        if rec_law_ixs.is_empty() {
            auto_imports.truncate(saved_rec_len);
            return None;
        }
        let mut unfold_imports = rec_imports.clone();
        unfold_imports.extend(guard_only_imports.iter().cloned());
        for gid in seen_rec.iter().copied().collect::<Vec<_>>() {
            if let Some(carrier_gid) = self.recursive_datatype_carriers.get(&gid) {
                if let Some(cls_idxs) = self.classifications_by_concl.get(carrier_gid) {
                    for &idx in cls_idxs {
                        if let Some((owner, name, _, _, cls_fact)) = self.classifications.get(idx) {
                            if !self.is_module_visible(*owner) {
                                continue;
                            }
                            let ix = auto_imports.intern(self.selected_fact(name, cls_fact));
                            if unfold_imports.iter().all(|(e, _)| *e != ix) {
                                unfold_imports.push((ix, cls_fact.clone()));
                            }
                        }
                    }
                }
            }
        }
        let rec_def_map = (!def_closure.by_head.is_empty()).then_some(&def_closure.by_head);
        if let Some(p) =
            self.prove_by_recursive_unfolding(ctx, &unfold_imports, rec_def_map, goal, auto_imports)
        {
            return Some((p, "unfold"));
        }
        // Fallback `Obvious` over recursive equation laws + canonical definitions (`R19-G3-P1-4`,
        // `R20-G6-P2-4`: NEVER expose uncited datatype constructor intro laws `guard_only_imports`,
        // carrier classifications, or global `self.notions`, and under `is_definition` require a
        // recursive equation law to be genuinely used — rejecting goals already provable without
        // `rec_imports`!).
        let rec_report = crate::obvious::prove_with_origins(ObviousRequest {
            ctx,
            imports: &rec_imports,
            definition_map: rec_def_map,
            definition_views: &[],
            local_def_outer_positions: &self.local_def_hyp_positions,
            notions: None,
            auto_imports: Some(auto_imports),
            goal,
            requirement: ProofRequirement::AnyObviousProof,
            budget: ObviousBudget::default().initial_slice(),
            policy: SearchPolicy::production(),
            max_depth: 6,
        });
        if let Ok(p) = rec_report.result {
            let (used_imps, _) = p.derivation().used_imports_and_external_hypotheses();
            let used_rec_law = used_imps.iter().any(|ix| rec_law_ixs.contains(ix));
            if used_rec_law {
                let laundered = is_definition
                    && obvious_prove_detailed(ObviousRequest {
                        ctx,
                        imports: &[],
                        definition_map: None,
                        definition_views: &[],
                        local_def_outer_positions: &[],
                        notions: None,
                        auto_imports: None,
                        goal,
                        requirement: ProofRequirement::AnyObviousProof,
                        budget: ObviousBudget::default().initial_slice(),
                        policy: SearchPolicy::production(),
                        max_depth: 6,
                    })
                    .result
                    .is_ok();
                if !laundered {
                    return Some((p, "obvious"));
                }
            }
        }
        auto_imports.truncate(saved_rec_len);
        None
    }

    /// Shared cited definition-aware `Obvious` entry point (mirrors Haskell `prepareObviousWith`,
    /// `Proof.hs:7254-7312`), used both by `Justification::ObviousReferences` and by the
    /// `Proof.hs:7465-7478` structure-predicate fast-path for `PreparedAuto (Just refs)`.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::declaration) fn run_cited_obvious_with_resolved(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        kind: crate::proof_archive::local::Kind,
        resolved_refs: &[(String, FrozenCheckedCore<GlobalId>)],
        cited_struct_views: &[(String, FrozenCheckedCore<GlobalId>)],
        budget: ObviousBudget,
        auto_imports: &mut ProofImports,
        mut trace: Option<&mut RuleTrace>,
    ) -> Result<crate::obvious::ObviousRunReport, CheckingError> {
        let mut cited_imports = Vec::with_capacity(resolved_refs.len() + cited_struct_views.len());
        for (position, (name, fact)) in resolved_refs.iter().chain(cited_struct_views).enumerate() {
            let ix = auto_imports.intern(self.selected_fact(name, fact));
            if cited_imports.iter().all(|(existing, _)| *existing != ix) {
                if let Some(trace) = &mut trace {
                    trace.bind(ix, position);
                }
                cited_imports.push((ix, fact.clone()));
            }
        }
        // Transitive closure of visible canonical definition views seeded from
        // `goal`, local hypotheses, and `selectedFacts` (`Proof.hs:7254-7263`,
        // including structure predicate definitions per `Structure/Generated.hs:136-146`),
        // kept separate from `cited_imports` for lazy on-demand unfolding.
        let def_closure = self.collect_canonical_definition_closure(
            std::iter::once(goal.term())
                .chain(ctx.hypotheses().iter().map(|h| h.term()))
                .chain(cited_imports.iter().map(|(_, f)| f.term())),
        );
        crate::proof_archive::local::run(
            kind,
            ObviousRequest {
                ctx,
                imports: &cited_imports,
                definition_map: (!def_closure.by_head.is_empty()).then_some(&def_closure.by_head),
                definition_views: &[],
                local_def_outer_positions: &self.local_def_hyp_positions,
                notions: None,
                auto_imports: Some(auto_imports),
                goal,
                requirement: ProofRequirement::AnyObviousProof,
                budget,
                policy: SearchPolicy::production(),
                max_depth: 8,
            },
            trace,
        )
    }
}
