//! Discharge assumptions, including nested implication and disjunction frontiers.

use super::*;

impl ModuleDriver {
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_assume_step<'p>(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        stmt: &felix_syntax::Stmt,
        rest: &'p Proof,
        auto_imports: &mut ProofImports,
        saved_contra: bool,
        saved_ind_boundary: InductionBoundary,
        saved_leading_var: Option<String>,
    ) -> Result<StepDispatch<'p>, CheckingError> {
        let env = self.elab_env();
        let (assumed, assumed_abbrs) = crate::elaboration::elaborate_stmt_checked_with_abbrs(
            &self.closure,
            ctx.global_typing(),
            scope,
            stmt,
            env,
        )
        .map_err(CheckingError::Elaboration)?;
        self.verify_pending_recursion_preconditions_in_ctx(ctx)?;
        // Haskell `Proof.hs:3664-3666` (`isAssumptiveGoal`, `R14-G6-P1-4`):
        // `Assume` is valid ONLY on implicational, negated, or disjunctive goals
        // (never `Assume ¬G` on a positive non-assumptive goal `G`).
        let is_imp = open_scoped_implication(goal).is_some();
        let is_neg = split_scoped_negation(goal).is_some();
        let is_or = felix_core::split_scoped_disjunction(goal).is_some();
        if !is_imp && !is_neg && !is_or {
            return Err(CheckingError::ProofStepMismatch(
                "assumed proposition requires an implication, negation, or disjunction goal".into(),
            ));
        }
        let saved_abbr_len = self.expanded_abbr_hyp_positions.len();
        let saved_local_defs = self.local_def_hyp_positions.len();
        let saved_owners = scope.struct_owners_len();
        let saved_guards = scope.active_guards_len();
        if let Err(err) = self.push_asserted_hypothesis_guard(scope, Some(stmt), assumed.term()) {
            scope.truncate_guards(saved_guards);
            scope.truncate_struct_owners(saved_owners);
            return Err(err);
        }
        // 1. Direct implication opening (`LooseDeduction.hs:273-282`, exact Core equality
        //    or content-addressed transparent alias equivalence `R16-G6-P1-3`).
        if let Some((prem, concl)) = open_scoped_implication(goal) {
            let alias_transport = if prem == assumed {
                None
            } else {
                self.try_transport_hyp_via_transparent_aliases(ctx, &prem, &assumed, auto_imports)?
            };
            if prem == assumed || alias_transport.is_some() {
                let saved_body_goal = if assumed_abbrs.is_empty()
                    && !self.claim_body_expanded_abbrs.is_empty()
                    && self.claim_body_goal_term.as_ref() == Some(goal.term())
                {
                    Some(self.claim_body_goal_term.replace(concl.term().clone()))
                } else {
                    None
                };
                let extended = ctx.extend_hypothesis(assumed.clone());
                if !assumed_abbrs.is_empty() {
                    self.expanded_abbr_hyp_positions
                        .push((ctx.hypotheses().len(), assumed_abbrs));
                }
                return Ok(StepDispatch::Tail {
                    next_ctx: extended,
                    next_goal: concl,
                    next_proof: rest,
                    frame: Box::new(ProofContFrame {
                        parent_ctx: ctx.clone(),
                        pop_scope_var: false,
                        saved_guards,
                        saved_owners,
                        saved_local_defs,
                        saved_abbr_hyps: saved_abbr_len,
                        saved_contra,
                        saved_ind_boundary,
                        saved_leading_var,
                        saved_body_abbrs: None,
                        saved_body_goal,
                        wrap: ProofContWrap::AssumeImp {
                            prem,
                            assumed,
                            alias_tr: alias_transport,
                        },
                    }),
                });
            }
        }
        // 2. Direct negation opening (`LooseDeduction.hs:283-292`, exact Core equality
        //    or content-addressed transparent alias equivalence, `R17-G6-P3`).
        if let Some(inner) = split_scoped_negation(goal) {
            let neg_alias_transport = if inner != assumed {
                self.try_transport_hyp_via_transparent_aliases(ctx, &inner, &assumed, auto_imports)?
            } else {
                None
            };
            if inner == assumed || neg_alias_transport.is_some() {
                let hyp_for_body = if neg_alias_transport.is_some() {
                    assumed.clone()
                } else {
                    inner.clone()
                };
                let extended = ctx.extend_hypothesis(hyp_for_body);
                if !assumed_abbrs.is_empty() {
                    self.expanded_abbr_hyp_positions
                        .push((ctx.hypotheses().len(), assumed_abbrs));
                }
                let falsum = falsum_scoped_core(ctx.types().clone());
                self.in_contradiction_scope = true;
                return Ok(StepDispatch::Tail {
                    next_ctx: extended,
                    next_goal: falsum,
                    next_proof: rest,
                    frame: Box::new(ProofContFrame {
                        parent_ctx: ctx.clone(),
                        pop_scope_var: false,
                        saved_guards,
                        saved_owners,
                        saved_local_defs,
                        saved_abbr_hyps: saved_abbr_len,
                        saved_contra,
                        saved_ind_boundary,
                        saved_leading_var,
                        saved_body_abbrs: None,
                        saved_body_goal: None,
                        wrap: ProofContWrap::AssumeNeg {
                            inner,
                            assumed,
                            alias_tr: neg_alias_transport,
                        },
                    }),
                });
            }
        }
        // 3. Classical disjunction opening (`LooseDeduction.hs:299-315`) &
        // 4. General `ConjunctiveFrontierOpening` (`LooseDeduction.hs:344-598`).
        let res = if let Some((lhs, rhs)) = felix_core::split_scoped_disjunction(goal) {
            self.check_assume_disjunction_step(
                marker,
                ctx,
                scope,
                goal,
                assumed,
                &assumed_abbrs,
                lhs,
                rhs,
                rest,
                auto_imports,
            )
        } else {
            self.check_assume_frontier_step(
                marker,
                ctx,
                scope,
                goal,
                assumed,
                &assumed_abbrs,
                rest,
                auto_imports,
            )
        };
        scope.truncate_guards(saved_guards);
        scope.truncate_struct_owners(saved_owners);
        self.expanded_abbr_hyp_positions.truncate(saved_abbr_len);
        res.map(StepDispatch::Done)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_assume_frontier_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        assumed: ScopedCheckedCore<GlobalId>,
        assumed_abbrs: &[GlobalId],
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        #[derive(Clone)]
        enum ConjTree {
            Leaf(ScopedCheckedCore<GlobalId>, Vec<bool>),
            Branch(Box<ConjTree>, Box<ConjTree>),
        }
        impl Drop for ConjTree {
            fn drop(&mut self) {
                if matches!(self, ConjTree::Leaf(_, _)) {
                    return;
                }
                let mut stack = Vec::new();
                if let ConjTree::Branch(l, r) = self {
                    let dummy =
                        ConjTree::Leaf(falsum_scoped_core(CoreContext::empty()), Vec::new());
                    stack.push(std::mem::replace(r.as_mut(), dummy.clone()));
                    stack.push(std::mem::replace(l.as_mut(), dummy));
                }
                while let Some(mut node) = stack.pop() {
                    if let ConjTree::Branch(ref mut l, ref mut r) = node {
                        let dummy =
                            ConjTree::Leaf(falsum_scoped_core(CoreContext::empty()), Vec::new());
                        stack.push(std::mem::replace(r.as_mut(), dummy.clone()));
                        stack.push(std::mem::replace(l.as_mut(), dummy));
                    }
                }
            }
        }
        fn build_tree(prop: ScopedCheckedCore<GlobalId>) -> ConjTree {
            enum Task {
                Split(ScopedCheckedCore<GlobalId>, Vec<bool>),
                Join,
            }
            let mut stk = vec![Task::Split(prop, Vec::new())];
            let mut out: Vec<ConjTree> = Vec::new();
            while let Some(t) = stk.pop() {
                match t {
                    Task::Split(p, path) => {
                        if let Some((l, r)) = felix_core::split_scoped_conjunction(&p) {
                            let mut rp = path.clone();
                            rp.push(true);
                            let mut lp = path;
                            lp.push(false);
                            stk.push(Task::Join);
                            stk.push(Task::Split(r, rp));
                            stk.push(Task::Split(l, lp));
                        } else {
                            out.push(ConjTree::Leaf(p, path));
                        }
                    }
                    Task::Join => {
                        let right = out.pop().expect("conj right");
                        let left = out.pop().expect("conj left");
                        out.push(ConjTree::Branch(Box::new(left), Box::new(right)));
                    }
                }
            }
            out.pop().expect("conj root")
        }
        fn collect_leaves(tree: &ConjTree) -> Vec<(Vec<bool>, ScopedCheckedCore<GlobalId>)> {
            let mut out = Vec::new();
            let mut stk = vec![tree];
            while let Some(node) = stk.pop() {
                match node {
                    ConjTree::Leaf(p, path) => out.push((path.clone(), p.clone())),
                    ConjTree::Branch(l, r) => {
                        stk.push(r.as_ref());
                        stk.push(l.as_ref());
                    }
                }
            }
            out
        }
        fn delete_selected(
            tree: &ConjTree,
            removed: &std::collections::HashSet<Vec<bool>>,
        ) -> Option<ConjTree> {
            enum Task<'a> {
                Visit(&'a ConjTree),
                Join,
            }
            let mut stk = vec![Task::Visit(tree)];
            let mut out: Vec<Option<ConjTree>> = Vec::new();
            while let Some(t) = stk.pop() {
                match t {
                    Task::Visit(ConjTree::Leaf(p, path)) => {
                        if removed.contains(path) {
                            out.push(None);
                        } else {
                            out.push(Some(ConjTree::Leaf(p.clone(), path.clone())));
                        }
                    }
                    Task::Visit(ConjTree::Branch(l, r)) => {
                        stk.push(Task::Join);
                        stk.push(Task::Visit(r.as_ref()));
                        stk.push(Task::Visit(l.as_ref()));
                    }
                    Task::Join => {
                        let right = out.pop().expect("del right");
                        let left = out.pop().expect("del left");
                        out.push(match (left, right) {
                            (None, None) => None,
                            (Some(x), None) | (None, Some(x)) => Some(x),
                            (Some(l), Some(r)) => Some(ConjTree::Branch(Box::new(l), Box::new(r))),
                        });
                    }
                }
            }
            out.pop().flatten()
        }
        fn tree_core(tree: &ConjTree) -> Option<ScopedCheckedCore<GlobalId>> {
            enum Task<'a> {
                Visit(&'a ConjTree),
                Join,
            }
            let mut stk = vec![Task::Visit(tree)];
            let mut out: Vec<ScopedCheckedCore<GlobalId>> = Vec::new();
            while let Some(t) = stk.pop() {
                match t {
                    Task::Visit(ConjTree::Leaf(p, _)) => out.push(p.clone()),
                    Task::Visit(ConjTree::Branch(l, r)) => {
                        stk.push(Task::Join);
                        stk.push(Task::Visit(r.as_ref()));
                        stk.push(Task::Visit(l.as_ref()));
                    }
                    Task::Join => {
                        let r = out.pop()?;
                        let l = out.pop()?;
                        out.push(felix_core::conjoin_scoped_core(&l, &r)?);
                    }
                }
            }
            out.pop()
        }
        fn project_path(
            ctx_full: &ProofContext<GlobalId>,
            hyp_ix: HypothesisIx,
            path: &[bool],
        ) -> Result<BuiltProof<GlobalId>, CheckingError> {
            let mut pf = hypothesis_proof(ctx_full, hyp_ix)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            for &go_right in path {
                pf = if go_right {
                    conjunction_right_proof(pf)
                } else {
                    conjunction_left_proof(pf)
                }
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            }
            Ok(pf)
        }
        fn assemble_residual_tree(
            ctx_full: &ProofContext<GlobalId>,
            hyp_ix: HypothesisIx,
            tree: &ConjTree,
        ) -> Result<BuiltProof<GlobalId>, CheckingError> {
            enum Task<'a> {
                Visit(&'a ConjTree),
                Join,
            }
            let mut stk = vec![Task::Visit(tree)];
            let mut out: Vec<BuiltProof<GlobalId>> = Vec::new();
            while let Some(t) = stk.pop() {
                match t {
                    Task::Visit(ConjTree::Leaf(_, path)) => {
                        out.push(project_path(ctx_full, hyp_ix, path)?);
                    }
                    Task::Visit(ConjTree::Branch(l, r)) => {
                        stk.push(Task::Join);
                        stk.push(Task::Visit(r.as_ref()));
                        stk.push(Task::Visit(l.as_ref()));
                    }
                    Task::Join => {
                        let r = out.pop().expect("join r");
                        let l = out.pop().expect("join l");
                        out.push(
                            felix_kernel::conjunction_introduction_proof(l, r)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?,
                        );
                    }
                }
            }
            Ok(out.pop().expect("assembled root"))
        }

        // Peel `P_0 → ... → P_{k-1} → (¬N | R)` (`LooseDeduction.makeFrontier`).
        let mut pos_prems: Vec<ScopedCheckedCore<GlobalId>> = Vec::new();
        let mut cur = goal.clone();
        while let Some((p, c)) = open_scoped_implication(&cur) {
            pos_prems.push(p);
            cur = c;
        }
        let (neg_prem, ord_rem) = match split_scoped_negation(&cur) {
            Some(n) => (Some(n), None),
            None => (None, Some(cur)),
        };
        let pos_trees: Vec<ConjTree> = pos_prems.iter().cloned().map(build_tree).collect();
        let neg_tree: Option<ConjTree> = neg_prem.clone().map(build_tree);

        // `None` = negative premise occurrence; `Some(i)` = positive premise `i` occurrence.
        type OccKey = (Option<usize>, Vec<bool>);
        let mut candidates: Vec<(OccKey, ScopedCheckedCore<GlobalId>)> = Vec::new();
        for (i, t) in pos_trees.iter().enumerate() {
            for (path, leaf) in collect_leaves(t) {
                candidates.push(((Some(i), path), leaf));
            }
        }
        if let Some(ref nt) = neg_tree {
            for (path, leaf) in collect_leaves(nt) {
                candidates.push(((None, path), leaf));
            }
        }
        if candidates.is_empty() {
            return Err(CheckingError::ProofStepMismatch(
                "Assume statement does not match goal assumption frontier".into(),
            ));
        }

        let supplied_tree = build_tree(assumed.clone());
        let supplied_leaves = collect_leaves(&supplied_tree);
        let mut used: std::collections::HashSet<OccKey> = std::collections::HashSet::new();
        let mut matched_map: std::collections::HashMap<Vec<bool>, OccKey> =
            std::collections::HashMap::new();
        let mut pos_removed: Vec<std::collections::HashSet<Vec<bool>>> =
            vec![std::collections::HashSet::new(); pos_trees.len()];
        let mut neg_removed: std::collections::HashSet<Vec<bool>> =
            std::collections::HashSet::new();
        for (s_path, s_val) in &supplied_leaves {
            let mut found_occ: Option<OccKey> = None;
            for (occ, c_val) in &candidates {
                if c_val == s_val && !used.contains(occ) {
                    found_occ = Some(occ.clone());
                    break;
                }
            }
            let Some(occ) = found_occ else {
                return Err(CheckingError::ProofStepMismatch(
                    "Assume statement does not match goal assumption frontier".into(),
                ));
            };
            used.insert(occ.clone());
            match &occ.0 {
                Some(i) => {
                    pos_removed[*i].insert(occ.1.clone());
                }
                None => {
                    neg_removed.insert(occ.1.clone());
                }
            }
            matched_map.insert(s_path.clone(), occ);
        }

        let res_pos_trees: Vec<Option<ConjTree>> = pos_trees
            .iter()
            .zip(pos_removed.iter())
            .map(|(t, rem)| delete_selected(t, rem))
            .collect();
        let res_neg_tree: Option<ConjTree> = neg_tree
            .as_ref()
            .and_then(|nt| delete_selected(nt, &neg_removed));

        // Rebuild residual proposition (`LooseDeduction.rebuildResidual`).
        let mut residual = if let Some(r) = ord_rem {
            r
        } else if let Some(ref rnt) = res_neg_tree {
            let core_n = tree_core(rnt).ok_or_else(|| {
                CheckingError::ProofStepMismatch("non-Prop residual negation".into())
            })?;
            felix_core::negate_scoped_core(&core_n).ok_or_else(|| {
                CheckingError::ProofStepMismatch("non-Prop residual negation".into())
            })?
        } else {
            falsum_scoped_core(ctx.types().clone())
        };
        for rt in res_pos_trees.iter().rev().flatten() {
            let p_core = tree_core(rt).ok_or_else(|| {
                CheckingError::ProofStepMismatch("non-Prop residual premise".into())
            })?;
            residual = felix_core::imply_scoped_core(&p_core, &residual).ok_or_else(|| {
                CheckingError::ProofStepMismatch("non-Prop residual implication".into())
            })?;
        }

        // Check `rest` strictly in `ctx.extend_hypothesis(assumed)` — ZERO phantom hypotheses!
        let ctx_assumed = ctx.extend_hypothesis(assumed.clone());
        if !assumed_abbrs.is_empty() {
            self.expanded_abbr_hyp_positions
                .push((ctx.hypotheses().len(), assumed_abbrs.to_vec()));
        }
        let prev_contra = self.in_contradiction_scope;
        if *residual.term() == CanonicalTerm::Falsum {
            self.in_contradiction_scope = true;
        }
        let body_res =
            self.check_proof_step(marker, &ctx_assumed, scope, &residual, rest, auto_imports);
        self.in_contradiction_scope = prev_contra;
        let body_pf = body_res?;

        let imp_assumed = implication_introduction_proof(assumed, body_pf)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let k = pos_prems.len();
        let mut ctx_after_pos = ctx.clone();
        for p in &pos_prems {
            ctx_after_pos = ctx_after_pos.extend_hypothesis(p.clone());
        }
        let ctx_full = if let Some(ref np) = neg_prem {
            ctx_after_pos.extend_hypothesis(np.clone())
        } else {
            ctx_after_pos.clone()
        };
        let m = k + usize::from(neg_prem.is_some());

        // Assemble `pf_assumed` inside `ctx_full` from the matched frontier leaves.
        let pf_assumed = {
            enum Task<'a> {
                Visit(&'a ConjTree),
                Join,
            }
            let mut stk = vec![Task::Visit(&supplied_tree)];
            let mut out: Vec<BuiltProof<GlobalId>> = Vec::new();
            while let Some(t) = stk.pop() {
                match t {
                    Task::Visit(ConjTree::Leaf(_, s_path)) => {
                        let (owner, f_path) = &matched_map[s_path];
                        let h_ix = match owner {
                            Some(i) => HypothesisIx(m - 1 - *i),
                            None => HypothesisIx(0),
                        };
                        out.push(project_path(&ctx_full, h_ix, f_path)?);
                    }
                    Task::Visit(ConjTree::Branch(l, r)) => {
                        stk.push(Task::Join);
                        stk.push(Task::Visit(r.as_ref()));
                        stk.push(Task::Visit(l.as_ref()));
                    }
                    Task::Join => {
                        let r = out.pop().expect("asm r");
                        let l = out.pop().expect("asm l");
                        out.push(
                            felix_kernel::conjunction_introduction_proof(l, r)
                                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?,
                        );
                    }
                }
            }
            out.pop().expect("asm root")
        };

        let mut cur_pf =
            implication_elimination_proof(imp_assumed.weaken_hypotheses(m), pf_assumed)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        for (i, maybe_rt) in res_pos_trees.iter().enumerate() {
            if let Some(rt) = maybe_rt {
                let pf_ri = assemble_residual_tree(&ctx_full, HypothesisIx(m - 1 - i), rt)?;
                cur_pf = implication_elimination_proof(cur_pf, pf_ri)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            }
        }
        if let Some(np) = neg_prem {
            if let Some(ref rnt) = res_neg_tree {
                let pf_rn = assemble_residual_tree(&ctx_full, HypothesisIx(0), rnt)?;
                cur_pf = negation_elimination_proof(&ctx_full, pf_rn, cur_pf)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            }
            cur_pf = negation_introduction_proof(&ctx_after_pos, np, cur_pf)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        for p in pos_prems.into_iter().rev() {
            cur_pf = implication_introduction_proof(p, cur_pf)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        }
        Ok(cur_pf)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_assume_disjunction_step(
        &mut self,
        marker: &str,
        ctx: &ProofContext<GlobalId>,
        scope: &mut ElaborationScope,
        goal: &ScopedCheckedCore<GlobalId>,
        assumed: ScopedCheckedCore<GlobalId>,
        assumed_abbrs: &[GlobalId],
        lhs: ScopedCheckedCore<GlobalId>,
        rhs: ScopedCheckedCore<GlobalId>,
        rest: &Proof,
        auto_imports: &mut ProofImports,
    ) -> Result<BuiltProof<GlobalId>, CheckingError> {
        let neg_lhs = felix_core::negate_scoped_core(&lhs)
            .ok_or_else(|| CheckingError::ProofStepMismatch("non-Prop disjunct".into()))?;
        // Haskell `LooseDeduction.classicalDisjunctionOpening` (`LooseDeduction.hs:306-308`):
        // only `assumed == ¬lhs` (or transparent-alias equivalent, `R17-G6-P3`) is accepted on `lhs ∨ rhs`.
        let disj_alias_transport = if assumed != neg_lhs {
            self.try_transport_hyp_via_transparent_aliases(ctx, &neg_lhs, &assumed, auto_imports)?
        } else {
            None
        };
        if assumed != neg_lhs && disj_alias_transport.is_none() {
            return Err(CheckingError::ProofStepMismatch(
                "Assume on a disjunction goal `P \\lor Q` must assume `\\neg P`".into(),
            ));
        }
        // Check `rest` strictly in `ctx.extend_hypothesis(hyp_for_body)` so phantom `¬(lhs ∨ rhs)`
        // never enters the proof context (`R14-G6-P1-4`).
        let hyp_for_body = if disj_alias_transport.is_some() {
            assumed.clone()
        } else {
            neg_lhs.clone()
        };
        let ctx_body = ctx.extend_hypothesis(hyp_for_body.clone());
        if !assumed_abbrs.is_empty() {
            self.expanded_abbr_hyp_positions
                .push((ctx.hypotheses().len(), assumed_abbrs.to_vec()));
        }
        let body_rhs = self.check_proof_step(marker, &ctx_body, scope, &rhs, rest, auto_imports)?;
        let imp_rhs = if let Some(tr_pf) = disj_alias_transport {
            let imp_assumed = implication_introduction_proof(assumed, body_rhs)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            let rhs_from_nl =
                implication_elimination_proof(imp_assumed.weaken_hypotheses(1), tr_pf)
                    .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
            implication_introduction_proof(neg_lhs, rhs_from_nl)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?
        } else {
            implication_introduction_proof(neg_lhs, body_rhs)
                .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?
        };

        let neg_goal = felix_core::negate_scoped_core(goal)
            .ok_or_else(|| CheckingError::ProofStepMismatch("non-Prop goal".into()))?;
        let ctx_neg_goal = ctx.extend_hypothesis(neg_goal.clone());
        let ctx_lhs = ctx_neg_goal.extend_hypothesis(lhs.clone());
        let h_lhs = hypothesis_proof(&ctx_lhs, HypothesisIx(0))
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let or_left = disjunction_left_proof(&ctx_lhs, h_lhs, rhs.clone())
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let h_neg_goal_in_lhs = hypothesis_proof(&ctx_lhs, HypothesisIx(1))
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let bot_lhs = negation_elimination_proof(&ctx_lhs, or_left, h_neg_goal_in_lhs)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let proof_neg_lhs = negation_introduction_proof(&ctx_neg_goal, lhs.clone(), bot_lhs)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let proof_rhs = implication_elimination_proof(imp_rhs.weaken_hypotheses(1), proof_neg_lhs)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let or_right = disjunction_right_proof(&ctx_neg_goal, lhs, proof_rhs)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let h_neg_goal = hypothesis_proof(&ctx_neg_goal, HypothesisIx(0))
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let bot = negation_elimination_proof(&ctx_neg_goal, or_right, h_neg_goal)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        let dbl_neg = negation_introduction_proof(ctx, neg_goal, bot)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))?;
        double_negation_elimination_proof(ctx, goal.clone(), dbl_neg)
            .map_err(|e| CheckingError::ProofStepMismatch(format!("{e:?}")))
    }
}
