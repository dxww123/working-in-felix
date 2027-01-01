//! Local alias normalization, equality transport and set extensionality.

use super::*;

impl ModuleDriver {
    /// Collect active local alias definitions `Bound(v) = rhs` introduced by `Proof::Define`
    /// (never ordinary `Assume` equalities), keyed by de Bruijn index `v`.
    pub(in crate::declaration) fn active_local_aliases(
        &self,
        ctx: &ProofContext<GlobalId>,
    ) -> BTreeMap<usize, (CanonicalTerm<GlobalId>, HypothesisIx)> {
        let mut aliases = BTreeMap::new();
        let total = ctx.hypotheses().len();
        for &pos in &self.local_def_hyp_positions {
            if pos >= total {
                continue;
            }
            let h_ix = HypothesisIx(total - 1 - pos);
            if let Some(hyp) = ctx.hypotheses().get(h_ix.0) {
                if let CanonicalTerm::Eq(CoreType::Set, l, r) = hyp.term() {
                    if let CanonicalTerm::Bound(v) = l.as_ref() {
                        aliases.insert(*v, ((**r).clone(), h_ix));
                    }
                }
            }
        }
        aliases
    }

    /// Aligned with Haskell `defaultScopePreparationWork = 262_144`
    /// (`Felix.Checking.Elaboration`, line 2925).
    const DEFAULT_SCOPE_PREPARATION_WORK: usize = 262_144;

    pub(in crate::declaration) fn normalize_term_via_aliases_budgeted(
        term: &CanonicalTerm<GlobalId>,
        aliases: &BTreeMap<usize, (CanonicalTerm<GlobalId>, HypothesisIx)>,
    ) -> Option<CanonicalTerm<GlobalId>> {
        let mut node_budget = Self::DEFAULT_SCOPE_PREPARATION_WORK;
        Self::normalize_term_via_aliases(term, aliases, 0, &mut node_budget)
    }

    /// 100% iterative, DAG-memoized alias normalization (no arbitrary recursion depth
    /// cap; cycle-safe via `active_aliases`, bounded only by Haskell's
    /// `defaultScopePreparationWork`).
    fn normalize_term_via_aliases(
        term: &CanonicalTerm<GlobalId>,
        aliases: &BTreeMap<usize, (CanonicalTerm<GlobalId>, HypothesisIx)>,
        init_depth: usize,
        node_budget: &mut usize,
    ) -> Option<CanonicalTerm<GlobalId>> {
        if aliases.is_empty() {
            return Some(term.clone());
        }
        enum Step {
            Visit(Arc<CanonicalTerm<GlobalId>>, usize),
            PopAlias(usize),
            FinishApp,
            FinishLam(CoreType),
            FinishNot,
            FinishAnd,
            FinishOr,
            FinishImp,
            FinishEq(CoreType),
            FinishForall(CoreType),
            FinishExists(CoreType),
        }
        let mut steps = vec![Step::Visit(Arc::new(term.clone()), init_depth)];
        let mut out: Vec<Arc<CanonicalTerm<GlobalId>>> = Vec::new();
        let mut active_aliases: Vec<usize> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::PopAlias(var) => {
                    let popped = active_aliases.pop();
                    debug_assert_eq!(popped, Some(var));
                }
                Step::Visit(cur, depth) => {
                    if *node_budget == 0 {
                        return None;
                    }
                    *node_budget -= 1;
                    match cur.as_ref() {
                        CanonicalTerm::Bound(i) if *i >= depth => {
                            let key = *i - depth;
                            if !active_aliases.contains(&key) {
                                if let Some((rhs, _)) = aliases.get(&key) {
                                    let shifted = if depth > 0 {
                                        felix_core::shift_canonical(depth, 0, rhs)
                                    } else {
                                        rhs.clone()
                                    };
                                    active_aliases.push(key);
                                    steps.push(Step::PopAlias(key));
                                    steps.push(Step::Visit(Arc::new(shifted), depth));
                                    continue;
                                }
                            }
                            out.push(cur);
                        }
                        CanonicalTerm::Bound(_)
                        | CanonicalTerm::Global(_)
                        | CanonicalTerm::Intrinsic(_)
                        | CanonicalTerm::LogicalSelect(_)
                        | CanonicalTerm::OpaqueInteger(_)
                        | CanonicalTerm::Falsum
                        | CanonicalTerm::Truth => out.push(cur),
                        CanonicalTerm::App(f, a) => {
                            steps.push(Step::FinishApp);
                            steps.push(Step::Visit(Arc::clone(a), depth));
                            steps.push(Step::Visit(Arc::clone(f), depth));
                        }
                        CanonicalTerm::Lam(ty, b) => {
                            steps.push(Step::FinishLam(ty.clone()));
                            steps.push(Step::Visit(Arc::clone(b), depth + 1));
                        }
                        CanonicalTerm::Not(p) => {
                            steps.push(Step::FinishNot);
                            steps.push(Step::Visit(Arc::clone(p), depth));
                        }
                        CanonicalTerm::And(l, r) => {
                            steps.push(Step::FinishAnd);
                            steps.push(Step::Visit(Arc::clone(r), depth));
                            steps.push(Step::Visit(Arc::clone(l), depth));
                        }
                        CanonicalTerm::Or(l, r) => {
                            steps.push(Step::FinishOr);
                            steps.push(Step::Visit(Arc::clone(r), depth));
                            steps.push(Step::Visit(Arc::clone(l), depth));
                        }
                        CanonicalTerm::Imp(l, r) => {
                            steps.push(Step::FinishImp);
                            steps.push(Step::Visit(Arc::clone(r), depth));
                            steps.push(Step::Visit(Arc::clone(l), depth));
                        }
                        CanonicalTerm::Eq(ty, l, r) => {
                            steps.push(Step::FinishEq(ty.clone()));
                            steps.push(Step::Visit(Arc::clone(r), depth));
                            steps.push(Step::Visit(Arc::clone(l), depth));
                        }
                        CanonicalTerm::Forall(ty, b) => {
                            steps.push(Step::FinishForall(ty.clone()));
                            steps.push(Step::Visit(Arc::clone(b), depth + 1));
                        }
                        CanonicalTerm::Exists(ty, b) => {
                            steps.push(Step::FinishExists(ty.clone()));
                            steps.push(Step::Visit(Arc::clone(b), depth + 1));
                        }
                    }
                }
                Step::FinishApp => {
                    let a = out.pop()?;
                    let f = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::App(f, a)));
                }
                Step::FinishLam(ty) => {
                    let b = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::Lam(ty, b)));
                }
                Step::FinishNot => {
                    let p = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::Not(p)));
                }
                Step::FinishAnd => {
                    let r = out.pop()?;
                    let l = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::And(l, r)));
                }
                Step::FinishOr => {
                    let r = out.pop()?;
                    let l = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::Or(l, r)));
                }
                Step::FinishImp => {
                    let r = out.pop()?;
                    let l = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::Imp(l, r)));
                }
                Step::FinishEq(ty) => {
                    let r = out.pop()?;
                    let l = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::Eq(ty, l, r)));
                }
                Step::FinishForall(ty) => {
                    let b = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::Forall(ty, b)));
                }
                Step::FinishExists(ty) => {
                    let b = out.pop()?;
                    out.push(Arc::new(CanonicalTerm::Exists(ty, b)));
                }
            }
        }
        out.pop().map(|a| (*a).clone())
    }

    /// 100% iterative proof builder for `term = normalize_term_via_aliases(term)`
    /// (zero native recursion depth cap; cycle-safe via `active_aliases`, bounded by
    /// Haskell's `defaultScopePreparationWork`).
    fn prove_term_eq_alias_normal_form(
        ctx: &ProofContext<GlobalId>,
        term: &CanonicalTerm<GlobalId>,
        aliases: &BTreeMap<usize, (CanonicalTerm<GlobalId>, HypothesisIx)>,
        node_budget: &mut usize,
    ) -> Option<(CanonicalTerm<GlobalId>, BuiltProof<GlobalId>)> {
        enum Step<'a> {
            Visit(&'a CanonicalTerm<GlobalId>),
            ComposeAlias(usize, BuiltProof<GlobalId>),
            CongApp,
        }
        let mut steps = vec![Step::Visit(term)];
        let mut out: Vec<(CanonicalTerm<GlobalId>, BuiltProof<GlobalId>)> = Vec::new();
        let mut active_aliases: Vec<usize> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(cur) => {
                    if *node_budget == 0 {
                        return None;
                    }
                    *node_budget -= 1;
                    match cur {
                        CanonicalTerm::Bound(i) => {
                            if !active_aliases.contains(i) {
                                if let Some((rhs, h_ix)) = aliases.get(i) {
                                    let p1 = hypothesis_proof(ctx, *h_ix).ok()?;
                                    active_aliases.push(*i);
                                    steps.push(Step::ComposeAlias(*i, p1));
                                    steps.push(Step::Visit(rhs));
                                    continue;
                                }
                            }
                            let sc = ctx.scoped_term(cur).ok()?;
                            let refl = equality_reflexivity_proof(sc).ok()?;
                            out.push((cur.clone(), refl));
                        }
                        CanonicalTerm::App(f, a) => {
                            steps.push(Step::CongApp);
                            steps.push(Step::Visit(a.as_ref()));
                            steps.push(Step::Visit(f.as_ref()));
                        }
                        _ => {
                            let norm =
                                Self::normalize_term_via_aliases(cur, aliases, 0, node_budget)?;
                            if norm != *cur {
                                return None;
                            }
                            let sc = ctx.scoped_term(cur).ok()?;
                            let refl = equality_reflexivity_proof(sc).ok()?;
                            out.push((cur.clone(), refl));
                        }
                    }
                }
                Step::ComposeAlias(var, p1) => {
                    let popped = active_aliases.pop();
                    debug_assert_eq!(popped, Some(var));
                    let (norm, p2) = out.pop()?;
                    let combined = Self::compose_equality_pair(ctx, p1, p2).ok()?;
                    out.push((norm, combined));
                }
                Step::CongApp => {
                    let (anorm, ap) = out.pop()?;
                    let (fnorm, fp) = out.pop()?;
                    let cong = equality_congruence_application_proof(fp, ap).ok()?;
                    out.push((CanonicalTerm::app(fnorm, anorm), cong));
                }
            }
        }
        out.pop()
    }

    /// Prove `a = b` purely from active `Proof::Define` local alias chains.
    pub(in crate::declaration) fn prove_alias_eq(
        ctx: &ProofContext<GlobalId>,
        a: &CanonicalTerm<GlobalId>,
        b: &CanonicalTerm<GlobalId>,
        aliases: &BTreeMap<usize, (CanonicalTerm<GlobalId>, HypothesisIx)>,
    ) -> Option<BuiltProof<GlobalId>> {
        if a == b {
            let sc = ctx.scoped_term(a).ok()?;
            return equality_reflexivity_proof(sc).ok();
        }
        let mut node_budget = Self::DEFAULT_SCOPE_PREPARATION_WORK;
        let (na, pa) = Self::prove_term_eq_alias_normal_form(ctx, a, aliases, &mut node_budget)?;
        let (nb, pb) = Self::prove_term_eq_alias_normal_form(ctx, b, aliases, &mut node_budget)?;
        if na != nb {
            return None;
        }
        let pb_sym = crate::kernel_helpers::eq_sym(ctx, pb).ok()?;
        Self::compose_equality_pair(ctx, pa, pb_sym).ok()
    }

    /// Collect all conjunct proofs obtainable from `ctx.hypotheses()` iteratively
    /// with DAG deduplication (`R12-G4-6`).
    pub(in crate::declaration) fn collect_conjunct_proofs(
        ctx: &ProofContext<GlobalId>,
    ) -> Vec<BuiltProof<GlobalId>> {
        let mut out = Vec::new();
        let mut seen: std::collections::HashSet<CanonicalTerm<GlobalId>> =
            std::collections::HashSet::new();
        let mut stack = Vec::new();
        for h_ix in (0..ctx.hypotheses().len()).rev() {
            if let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) {
                stack.push(hp);
            }
        }
        while let Some(p) = stack.pop() {
            let term = p.statement().term();
            if !seen.insert(term.clone()) {
                continue;
            }
            let is_and = matches!(term, CanonicalTerm::And(_, _));
            out.push(p.clone());
            if is_and {
                if let Ok(r) = conjunction_right_proof(p.clone()) {
                    stack.push(r);
                }
                if let Ok(l) = conjunction_left_proof(p) {
                    stack.push(l);
                }
            }
        }
        out
    }

    /// Rewrite a proof of `pred(from)` into a proof of `pred(to)` using `eq_proof: from = to`.
    pub(in crate::declaration) fn rewrite_unary_set_pred(
        ctx: &ProofContext<GlobalId>,
        pred_body_with_b0: CanonicalTerm<GlobalId>,
        prop_proof: BuiltProof<GlobalId>,
        eq_proof: BuiltProof<GlobalId>,
    ) -> Option<BuiltProof<GlobalId>> {
        let (_, from, to) = felix_core::split_scoped_equality(eq_proof.statement())?;
        let pred_lam = CanonicalTerm::lam(CoreType::Set, pred_body_with_b0.clone());
        let pred_scoped = ctx.scoped_term(&pred_lam).ok()?;
        let refl_pred = equality_reflexivity_proof(pred_scoped).ok()?;
        let cong = equality_congruence_application_proof(refl_pred, eq_proof).ok()?;
        let p_from = felix_core::instantiate_canonical(from.term(), &pred_body_with_b0);
        let p_to = felix_core::instantiate_canonical(to.term(), &pred_body_with_b0);
        let target_eq_term = CanonicalTerm::eq_term(CoreType::Prop, p_from, p_to);
        let target_eq = ctx.scoped_term(&target_eq_term).ok()?;
        let conv = conversion_proof(ctx, cong, target_eq).ok()?;
        equality_modus_ponens_proof(conv, prop_proof).ok()
    }

    /// Attempt a direct kernel-replayed set extensionality proof for `A = B` using
    /// `FoundationAxiomTag::SetExtensionality`, unfolding transparent predicate definitions
    /// (like `subseteq`, `phase5_contained`, `phase5_coextensional`) and local `Proof::Define`
    /// aliases (`definition-set-extensionality.tex`, `exact-set-extensionality-mismatch.tex`).
    pub(super) fn try_prove_set_ext_in_kernel(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        auto_imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        let CanonicalTerm::Eq(CoreType::Set, lhs, rhs) = goal.term() else {
            return None;
        };

        // Haskell `Proof.hs:5971-5977, 6058-6124, 6342-6381` (`prepareSetExtensionality` /
        // `exposeEvidenceRow`, `R17-G6-P2-4`):
        // - Collect direct conjuncts from local hypotheses (newest first).
        // - Follow a linear chain of `DefinitionPointwiseView` unfoldings WITHOUT splitting
        //   `And` inside an unfolded definition body and WITHOUT normalizing through local
        //   `Define` aliases.
        let initial_conjs = Self::collect_conjunct_proofs(ctx);
        let mut exposed: Vec<BuiltProof<GlobalId>> = Vec::with_capacity(initial_conjs.len());
        let mut seen_terms: std::collections::BTreeSet<CanonicalTerm<GlobalId>> =
            std::collections::BTreeSet::new();
        for mut cur in initial_conjs {
            let t0 = cur.statement().term().clone();
            if !seen_terms.insert(t0) {
                continue;
            }
            exposed.push(cur.clone());
            loop {
                let t = cur.statement().term().clone();
                let (head, args) = t.application_spine();
                let CanonicalTerm::Global(gid) = head else {
                    break;
                };
                if self.struct_ext_laws.contains_key(gid) {
                    break;
                }
                let mentions_endpoint = args
                    .iter()
                    .any(|a| *a == lhs.as_ref() || *a == rhs.as_ref());
                if !mentions_endpoint {
                    break;
                }
                let Some((name, def_fact)) = self
                    .visible_definition_fact(*gid)
                    .or_else(|| self.visible_abbreviation_fact(*gid))
                else {
                    break;
                };
                let def_fact = def_fact.clone();
                let arg_terms: Vec<CanonicalTerm<GlobalId>> =
                    args.iter().map(|a| (*a).clone()).collect();
                let ix = auto_imports.intern(self.selected_fact(name, &def_fact));
                let Ok(spec) = crate::kernel_helpers::use_import(ctx, (ix, &def_fact), &arg_terms)
                else {
                    break;
                };
                let CanonicalTerm::Eq(CoreType::Prop, l_eq, _) = spec.statement().term() else {
                    break;
                };
                if **l_eq != t {
                    break;
                }
                let Ok(unfolded) = equality_modus_ponens_proof(spec, cur) else {
                    break;
                };
                let ut = unfolded.statement().term().clone();
                if !seen_terms.insert(ut) {
                    break;
                }
                exposed.push(unfolded.clone());
                cur = unfolded;
            }
        }

        let recognize_mem_b0 = |t: &CanonicalTerm<GlobalId>| -> Option<CanonicalTerm<GlobalId>> {
            let (h, args) = t.application_spine();
            if *h == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member)
                && args.len() == 2
                && *args[0] == CanonicalTerm::Bound(0)
            {
                unshift_unused_binder(args[1], 0)
            } else {
                None
            }
        };

        let mut p_lr: Option<BuiltProof<GlobalId>> = None;
        let mut p_rl: Option<BuiltProof<GlobalId>> = None;

        for p in &exposed {
            if p_lr.is_some() && p_rl.is_some() {
                break;
            }
            let CanonicalTerm::Forall(CoreType::Set, body) = p.statement().term() else {
                continue;
            };
            match body.as_ref() {
                CanonicalTerm::Imp(prem, concl) => {
                    if let (Some(a0), Some(b0)) = (recognize_mem_b0(prem), recognize_mem_b0(concl))
                    {
                        if p_lr.is_none() && a0 == **lhs && b0 == **rhs {
                            p_lr = Some(p.clone());
                        }
                        if p_rl.is_none() && a0 == **rhs && b0 == **lhs {
                            p_rl = Some(p.clone());
                        }
                    }
                }
                CanonicalTerm::Eq(CoreType::Prop, l_eq, r_eq) => {
                    if let (Some(a0), Some(b0)) = (recognize_mem_b0(l_eq), recognize_mem_b0(r_eq)) {
                        let matches_fwd = a0 == **lhs && b0 == **rhs;
                        let matches_rev = a0 == **rhs && b0 == **lhs;
                        if matches_fwd || matches_rev {
                            let build_dir = |flip: bool| -> Option<BuiltProof<GlobalId>> {
                                let ps = p.statement().clone();
                                let ctx_p = ctx.extend_hypothesis(ps.clone());
                                let ctx_x = ctx_p.extend_binder(CoreType::Set);
                                let x_sc = ctx_x.scoped_term(&CanonicalTerm::Bound(0)).ok()?;
                                let p_w = hypothesis_proof(&ctx_x, HypothesisIx(0)).ok()?;
                                let spec = forall_elimination_proof(p_w, x_sc).ok()?;
                                let oriented = if flip {
                                    crate::kernel_helpers::eq_sym(&ctx_x, spec).ok()?
                                } else {
                                    spec
                                };
                                let CanonicalTerm::Eq(CoreType::Prop, prem_t, _) =
                                    oriented.statement().term()
                                else {
                                    return None;
                                };
                                let prem_sc = ctx_x.scoped_term(prem_t).ok()?;
                                let ctx_h = ctx_x.extend_hypothesis(prem_sc.clone());
                                let h0 = hypothesis_proof(&ctx_h, HypothesisIx(0)).ok()?;
                                let ori_w = oriented.weaken_hypotheses(1);
                                let concl_p = equality_modus_ponens_proof(ori_w, h0).ok()?;
                                let imp_p =
                                    implication_introduction_proof(prem_sc, concl_p).ok()?;
                                let fa_p =
                                    forall_introduction_proof(&ctx_p, CoreType::Set, imp_p).ok()?;
                                let cut = implication_introduction_proof(ps, fa_p).ok()?;
                                implication_elimination_proof(cut, p.clone()).ok()
                            };
                            if matches_fwd {
                                if p_lr.is_none() {
                                    p_lr = build_dir(false);
                                }
                                if p_rl.is_none() {
                                    p_rl = build_dir(true);
                                }
                            } else {
                                if p_lr.is_none() {
                                    p_lr = build_dir(true);
                                }
                                if p_rl.is_none() {
                                    p_rl = build_dir(false);
                                }
                            }
                        }
                    }
                }
                // Mirror Haskell `Proof.hs:6058-6124, 6232-6250` (`R19-G6-P2-3`):
                // only `∀x. x ∈ A ↔ x ∈ B` (`Eq(Prop, ...)`) and `∀x. x ∈ A → x ∈ B` /
                // `∀x. x ∈ B → x ∈ A` are accepted, NOT `∀x. (x ∈ A → x ∈ B) ∧ (x ∈ B → x ∈ A)`.
                _ => {}
            }
        }

        let lr_p = p_lr?;
        let rl_p = p_rl?;
        let lhs_sc = ctx.scoped_term(lhs).ok()?;
        let rhs_sc = ctx.scoped_term(rhs).ok()?;
        let ax = felix_kernel::foundation_proof(ctx, FoundationAxiomTag::SetExtensionality);
        let p1 = forall_elimination_proof(ax, lhs_sc).ok()?;
        let p2 = forall_elimination_proof(p1, rhs_sc).ok()?;
        let p3 = implication_elimination_proof(p2, lr_p).ok()?;
        implication_elimination_proof(p3, rl_p).ok()
    }
}
