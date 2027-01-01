//! Canonical definition view catalogue, 5-slot `RootObservation` extraction, and kernel-replayed
//! specialization for `Pointwise`, `Exact` (higher-order congruence!), and `Membership` views
//! (`Felix.Checking.DefinitionView`, `Obvious/Driver.hs:10244-10630`).

use std::collections::{BTreeMap, HashSet};

use felix_core::{
    split_scoped_equality, CanonicalTerm, CoreIntrinsicTag, CoreType, FrozenCheckedCore,
    ScopedCheckedCore,
};
use felix_kernel::{
    equality_congruence_application_proof, equality_modus_ponens_proof, equality_reflexivity_proof,
    forall_elimination_proof, hypothesis_proof, imported_proof, BuiltProof, ConversionPool,
    HypothesisIx, ImportIx, ProofContext,
};

use crate::identity::GlobalId;

use super::conversion::{is_convertible_checked, try_convert_proof, try_residualize_head};
use super::{ObviousError, ObviousLimit};

/// Canonical definition association kind (`Felix.Checking.DefinitionView.DefinitionViewKind`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum DefinitionViewKind {
    Pointwise,
    Exact,
    Membership,
}

/// One typed canonical definition view available to an `Obvious` proof request.
#[derive(Clone, Debug)]
pub enum ObviousDefinitionView {
    /// Imported declaration canonical view (`DefinitionPointwiseView` / `Exact` / `Membership`).
    Imported {
        object: GlobalId,
        kind: DefinitionViewKind,
        fact: FrozenCheckedCore<GlobalId>,
    },
    /// Active local definition hypothesis (`ProofLocalDefinition` / `ProofLocalConstruction*`),
    /// storing its **outer-first** position (`0` = oldest hypothesis pushed into root `ctx`).
    Local {
        outer_hyp_pos: usize,
        kind: DefinitionViewKind,
    },
}

/// Classify a closed or scoped canonical definition equation into `Membership`, `Pointwise`,
/// or `Exact` (`Declaration.hs:2508-2525`, `Proof.hs:8008-8036`).
pub fn classify_definition_view_kind(term: &CanonicalTerm<GlobalId>) -> DefinitionViewKind {
    let mut binder_count = 0usize;
    let mut cur = term;
    while let CanonicalTerm::Forall(_, body) = cur {
        binder_count += 1;
        cur = body.as_ref();
    }
    if let CanonicalTerm::Eq(op_ty, left, _right) = cur {
        if let CanonicalTerm::App(lhs, _set_t) = left.as_ref() {
            if let CanonicalTerm::App(intr, _elem) = lhs.as_ref() {
                if **intr == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member) {
                    return DefinitionViewKind::Membership;
                }
            }
        }
        if binder_count == 0 && matches!(op_ty, CoreType::Arrow(_, _)) {
            return DefinitionViewKind::Exact;
        }
        if binder_count == 0 {
            // Unquantified `c = rhs` works identically for both `Exact` and `Pointwise` (`args = []`);
            // mark `Pointwise` for ordinary constant definitions (matching `exact-obvious.tex`).
            return DefinitionViewKind::Pointwise;
        }
        return DefinitionViewKind::Pointwise;
    }
    DefinitionViewKind::Exact
}

/// Extract the defined subject term (`Global(gid)` or ambient `Bound(ix)`) of a definition view.
pub fn view_subject_global(
    kind: DefinitionViewKind,
    term: &CanonicalTerm<GlobalId>,
) -> Option<GlobalId> {
    let mut cur = term;
    while let CanonicalTerm::Forall(_, body) = cur {
        cur = body.as_ref();
    }
    let CanonicalTerm::Eq(_, left, _) = cur else {
        return None;
    };
    let candidate = match kind {
        DefinitionViewKind::Membership => {
            if let CanonicalTerm::App(lhs, set_t) = left.as_ref() {
                if let CanonicalTerm::App(intr, _) = lhs.as_ref() {
                    if **intr == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member) {
                        set_t.as_ref()
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        DefinitionViewKind::Pointwise | DefinitionViewKind::Exact => left.as_ref(),
    };
    match candidate.application_spine().0 {
        CanonicalTerm::Global(gid) => Some(*gid),
        _ => None,
    }
}

/// The 5 root observation slots for lazy definition unfolding (`Obvious/Driver.hs`).
#[derive(Clone, Debug)]
pub enum RootObservation {
    /// Whole predicate `P(a1..ak)` (or negated `¬P(a1..ak)` with `negated = true`).
    Predicate {
        negated: bool,
        subject: CanonicalTerm<GlobalId>,
        args: Vec<CanonicalTerm<GlobalId>>,
        defined_term: CanonicalTerm<GlobalId>,
    },
    /// Membership `elem ∈ S(p1..pk)` (or negated `elem ∉ S(p1..pk)`).
    Membership {
        negated: bool,
        element: CanonicalTerm<GlobalId>,
        set_subject: CanonicalTerm<GlobalId>,
        set_args: Vec<CanonicalTerm<GlobalId>>,
        set_term: CanonicalTerm<GlobalId>,
    },
    /// LHS of an equality `f(a1..ak) = rhs` (or `f(a1..ak) ≠ rhs`).
    EqualityLeft {
        negated: bool,
        op_ty: CoreType,
        subject: CanonicalTerm<GlobalId>,
        args: Vec<CanonicalTerm<GlobalId>>,
        defined_term: CanonicalTerm<GlobalId>,
        other_side: CanonicalTerm<GlobalId>,
    },
    /// RHS of an equality `lhs = g(a1..ak)` (or `lhs ≠ g(a1..ak)`).
    EqualityRight {
        negated: bool,
        op_ty: CoreType,
        subject: CanonicalTerm<GlobalId>,
        args: Vec<CanonicalTerm<GlobalId>>,
        defined_term: CanonicalTerm<GlobalId>,
        other_side: CanonicalTerm<GlobalId>,
    },
    /// Argument `arg_pos` inside a predicate or membership `P(..., f(a1..ak), ...)`
    /// (fixes `joinability_relation_type`, `reduction.tex`, and local-alias predicate arguments!).
    PredicateArgument {
        negated: bool,
        outer_atom: CanonicalTerm<GlobalId>,
        arg_index: usize,
        subject: CanonicalTerm<GlobalId>,
        args: Vec<CanonicalTerm<GlobalId>>,
        defined_term: CanonicalTerm<GlobalId>,
    },
}

/// Extract all immediate `RootObservation`s from a proposition `term` in deterministic priority order.
pub fn observe_proposition_roots(term: &CanonicalTerm<GlobalId>) -> Vec<RootObservation> {
    let (negated, inner) = match term {
        CanonicalTerm::Not(p) => (true, p.as_ref()),
        other => (false, other),
    };
    let mut out = Vec::new();
    match inner {
        CanonicalTerm::Eq(op_ty, lhs, rhs) => {
            let (lh, largs) = lhs.application_spine();
            if matches!(lh, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)) {
                out.push(RootObservation::EqualityLeft {
                    negated,
                    op_ty: op_ty.clone(),
                    subject: lh.clone(),
                    args: largs.into_iter().cloned().collect(),
                    defined_term: lhs.as_ref().clone(),
                    other_side: rhs.as_ref().clone(),
                });
            }
            let (rh, rargs) = rhs.application_spine();
            if matches!(rh, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)) {
                out.push(RootObservation::EqualityRight {
                    negated,
                    op_ty: op_ty.clone(),
                    subject: rh.clone(),
                    args: rargs.into_iter().cloned().collect(),
                    defined_term: rhs.as_ref().clone(),
                    other_side: lhs.as_ref().clone(),
                });
            }
            // Also observe 1-level-deep arguments of compound `Set` equality operands
            // (e.g. `apply(f, x) = y` when `f` is defined as `graphOn(...)`).
        }
        CanonicalTerm::App(_, _) => {
            if let Some((elem, set_t)) = crate::notion::formula_index::member_parts(inner) {
                let (sh, sargs) = set_t.application_spine();
                if matches!(sh, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)) {
                    out.push(RootObservation::Membership {
                        negated,
                        element: elem.clone(),
                        set_subject: sh.clone(),
                        set_args: sargs.into_iter().cloned().collect(),
                        set_term: set_t.clone(),
                    });
                }
                // Also observe defined `elem` inside `elem ∈ S` (e.g. `joinabilityRelation ∈ ...`).
                let (eh, eargs) = elem.application_spine();
                if matches!(eh, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)) {
                    out.push(RootObservation::PredicateArgument {
                        negated,
                        outer_atom: inner.clone(),
                        arg_index: 0,
                        subject: eh.clone(),
                        args: eargs.into_iter().cloned().collect(),
                        defined_term: elem.clone(),
                    });
                }
            } else {
                let (head, args) = inner.application_spine();
                if matches!(head, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)) {
                    out.push(RootObservation::Predicate {
                        negated,
                        subject: head.clone(),
                        args: args.iter().map(|a| (*a).clone()).collect(),
                        defined_term: inner.clone(),
                    });
                }
                // Observe each argument `arg_i = f(b1..bm)` (5th Haskell `RootObservation` slot!).
                for (i, arg) in args.iter().enumerate() {
                    let (ah, aargs) = arg.application_spine();
                    if matches!(ah, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)) {
                        out.push(RootObservation::PredicateArgument {
                            negated,
                            outer_atom: inner.clone(),
                            arg_index: i,
                            subject: ah.clone(),
                            args: aargs.into_iter().cloned().collect(),
                            defined_term: (*arg).clone(),
                        });
                    }
                }
            }
        }
        CanonicalTerm::Global(_) => {
            out.push(RootObservation::Predicate {
                negated,
                subject: inner.clone(),
                args: Vec::new(),
                defined_term: inner.clone(),
            });
        }
        _ => {}
    }
    out
}

/// Also extract nested defined `Global` applications inside `term` (depth-bounded, iterative)
/// for publishing equations `f(a1..ak) = rhs` into `RefutationSession` (e.g. `x ∈ f(c)` where `c` is defined).
pub fn collect_nested_defined_terms(
    root: &CanonicalTerm<GlobalId>,
    catalogue: &DefinitionCatalogue,
    limit: usize,
) -> Vec<(
    GlobalId,
    Vec<CanonicalTerm<GlobalId>>,
    CanonicalTerm<GlobalId>,
)> {
    let mut out = Vec::new();
    let mut seen_terms: HashSet<CanonicalTerm<GlobalId>> = HashSet::new();
    let mut stack = vec![root];
    let mut visited_ptrs: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        if out.len() >= limit {
            break;
        }
        if !visited_ptrs.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        match cur {
            CanonicalTerm::Global(gid) => {
                if catalogue.has_global(*gid) && seen_terms.insert(cur.clone()) {
                    out.push((*gid, Vec::new(), cur.clone()));
                }
            }
            CanonicalTerm::App(f, a) => {
                let (h, args) = cur.application_spine();
                if let CanonicalTerm::Global(gid) = h {
                    if catalogue.has_global(*gid) && seen_terms.insert(cur.clone()) {
                        out.push((*gid, args.into_iter().cloned().collect(), cur.clone()));
                    }
                }
                stack.push(a.as_ref());
                stack.push(f.as_ref());
            }
            CanonicalTerm::Not(p) => stack.push(p.as_ref()),
            CanonicalTerm::And(l, r)
            | CanonicalTerm::Or(l, r)
            | CanonicalTerm::Imp(l, r)
            | CanonicalTerm::Eq(_, l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            _ => {}
        }
    }
    out
}

/// Indexed catalogue of visible canonical definition views (priority: cited > local > imported).
#[derive(Clone, Debug, Default)]
pub struct DefinitionCatalogue {
    imported_by_key: BTreeMap<(DefinitionViewKind, GlobalId), Vec<FrozenCheckedCore<GlobalId>>>,
    known_globals: HashSet<GlobalId>,
    /// Outer-first local definition hypothesis positions with their `DefinitionViewKind`.
    pub local_views: Vec<(usize, DefinitionViewKind)>,
    /// Term set of all imported canonical views (for exact `MustUseCanonicalDefinition` accounting).
    pub canonical_import_terms: HashSet<CanonicalTerm<GlobalId>>,
    /// Number of ambient hypotheses at the root `ProofContext` (for mapping `outer_hyp_pos` -> `HypothesisIx`).
    pub root_hyp_count: usize,
    /// Number of ambient binders at the root `ProofContext`.
    pub root_binder_count: usize,
}

impl DefinitionCatalogue {
    pub fn from_map_and_locals(
        root_ctx: &ProofContext<GlobalId>,
        map: Option<&BTreeMap<GlobalId, Vec<FrozenCheckedCore<GlobalId>>>>,
        extra_views: &[ObviousDefinitionView],
        local_def_outer_positions: &[usize],
    ) -> Self {
        let mut cat = Self {
            imported_by_key: BTreeMap::new(),
            known_globals: HashSet::new(),
            local_views: Vec::new(),
            canonical_import_terms: HashSet::new(),
            root_hyp_count: root_ctx.hypotheses().len(),
            root_binder_count: root_ctx.types().len(),
        };
        if let Some(m) = map {
            for (&gid, facts) in m {
                for fact in facts {
                    let kind = classify_definition_view_kind(fact.term());
                    cat.add_imported(gid, kind, fact.clone());
                }
            }
        }
        for v in extra_views {
            match v {
                ObviousDefinitionView::Imported { object, kind, fact } => {
                    cat.add_imported(*object, *kind, fact.clone());
                }
                ObviousDefinitionView::Local {
                    outer_hyp_pos,
                    kind,
                } => {
                    if *outer_hyp_pos < cat.root_hyp_count
                        && !cat.local_views.contains(&(*outer_hyp_pos, *kind))
                    {
                        cat.local_views.push((*outer_hyp_pos, *kind));
                    }
                }
            }
        }
        for &pos in local_def_outer_positions {
            if pos < cat.root_hyp_count {
                let h_ix = cat.root_hyp_count - 1 - pos;
                if let Some(hyp) = root_ctx.hypotheses().get(h_ix) {
                    let kind = classify_definition_view_kind(hyp.term());
                    if !cat.local_views.contains(&(pos, kind)) {
                        cat.local_views.push((pos, kind));
                    }
                }
            }
        }
        cat
    }

    pub fn add_imported(
        &mut self,
        gid: GlobalId,
        kind: DefinitionViewKind,
        fact: FrozenCheckedCore<GlobalId>,
    ) {
        self.known_globals.insert(gid);
        self.canonical_import_terms.insert(fact.term().clone());
        let bucket = self.imported_by_key.entry((kind, gid)).or_default();
        if !bucket.iter().any(|existing| existing == &fact) {
            bucket.push(fact);
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.known_globals.is_empty() && self.local_views.is_empty()
    }

    #[inline]
    pub fn has_global(&self, gid: GlobalId) -> bool {
        self.known_globals.contains(&gid)
    }

    /// True iff `proof` used at least one canonical imported view OR local definition hypothesis!
    pub fn proof_uses_canonical(
        &self,
        proof: &BuiltProof<GlobalId>,
        imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
        auto_imports: Option<&[FrozenCheckedCore<GlobalId>]>,
        current_ctx_hyp_count: usize,
    ) -> bool {
        let (used_imps, used_hyps) = proof.derivation().used_imports_and_external_hypotheses();
        for imp_ix in used_imps {
            let fact_opt = imports
                .iter()
                .find(|(ix, _)| *ix == imp_ix)
                .map(|(_, f)| f)
                .or_else(|| auto_imports.and_then(|ai| ai.get(imp_ix.0)));
            if let Some(fact) = fact_opt {
                if self.canonical_import_terms.contains(fact.term()) {
                    return true;
                }
            }
        }
        for &(outer_pos, _) in &self.local_views {
            if outer_pos < current_ctx_hyp_count {
                let h_ix = HypothesisIx(current_ctx_hyp_count - 1 - outer_pos);
                if used_hyps.contains(&h_ix) {
                    return true;
                }
            }
        }
        false
    }

    /// Resolve the current `HypothesisIx` of a root-level local definition hypothesis inside
    /// a (possibly extended) `ctx`.
    pub fn local_hyp_proof(
        &self,
        ctx: &ProofContext<GlobalId>,
        outer_pos: usize,
    ) -> Option<BuiltProof<GlobalId>> {
        let total = ctx.hypotheses().len();
        if outer_pos >= self.root_hyp_count || outer_pos >= total {
            return None;
        }
        hypothesis_proof(ctx, HypothesisIx(total - 1 - outer_pos)).ok()
    }

    /// Return specialized equation proofs `lhs = rhs` matching `subject(args)` (or `elem ∈ subject(args)`
    /// for `Membership`), trying `preferred_kinds` in exact Haskell priority order!
    #[allow(clippy::too_many_arguments)]
    pub fn specialize_for_observation(
        &self,
        ctx: &ProofContext<GlobalId>,
        obs: &RootObservation,
        auto_imports: &mut Option<&mut Vec<FrozenCheckedCore<GlobalId>>>,
        cited_imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        work: &mut usize,
    ) -> Result<Vec<(DefinitionViewKind, BuiltProof<GlobalId>)>, ObviousError> {
        self.specialize_for_observation_inner(
            ctx,
            obs,
            auto_imports,
            cited_imports,
            pool,
            conv_spent,
            work,
            false,
        )
    }

    /// Like `specialize_for_observation`, restricted strictly to local definition views
    /// (`Driver.hs:6189` `FocusedLocalFacts`).
    #[allow(clippy::too_many_arguments)]
    pub fn specialize_local_for_observation(
        &self,
        ctx: &ProofContext<GlobalId>,
        obs: &RootObservation,
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        work: &mut usize,
    ) -> Result<Vec<(DefinitionViewKind, BuiltProof<GlobalId>)>, ObviousError> {
        if self.local_views.is_empty() {
            return Ok(Vec::new());
        }
        let mut no_auto: Option<&mut Vec<FrozenCheckedCore<GlobalId>>> = None;
        self.specialize_for_observation_inner(
            ctx,
            obs,
            &mut no_auto,
            &[],
            pool,
            conv_spent,
            work,
            true,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn specialize_for_observation_inner(
        &self,
        ctx: &ProofContext<GlobalId>,
        obs: &RootObservation,
        auto_imports: &mut Option<&mut (impl crate::obvious::AutoImports + ?Sized)>,
        cited_imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
        work: &mut usize,
        local_only: bool,
    ) -> Result<Vec<(DefinitionViewKind, BuiltProof<GlobalId>)>, ObviousError> {
        type ObsSpec<'o> = (
            &'static [DefinitionViewKind],
            &'o CanonicalTerm<GlobalId>,
            Vec<CanonicalTerm<GlobalId>>,
            CanonicalTerm<GlobalId>,
        );
        let (preferred_kinds, subject, args, expected_lhs): ObsSpec<'_> = match obs {
            RootObservation::Membership {
                element,
                set_subject,
                set_args,
                set_term,
                ..
            } => (
                &[
                    DefinitionViewKind::Membership,
                    DefinitionViewKind::Pointwise,
                    DefinitionViewKind::Exact,
                ],
                set_subject,
                set_args.clone(),
                CanonicalTerm::app(
                    CanonicalTerm::app(
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                        element.clone(),
                    ),
                    set_term.clone(),
                ),
            ),
            RootObservation::Predicate {
                subject,
                args,
                defined_term,
                ..
            }
            | RootObservation::EqualityLeft {
                subject,
                args,
                defined_term,
                ..
            }
            | RootObservation::EqualityRight {
                subject,
                args,
                defined_term,
                ..
            }
            | RootObservation::PredicateArgument {
                subject,
                args,
                defined_term,
                ..
            } => (
                &[DefinitionViewKind::Pointwise, DefinitionViewKind::Exact],
                subject,
                args.clone(),
                defined_term.clone(),
            ),
        };

        let mut results = Vec::new();
        for &kind in preferred_kinds {
            let has_local = self.local_views.iter().any(|&(_, lkind)| lkind == kind);
            let imported_facts = if !local_only {
                if let CanonicalTerm::Global(gid) = subject {
                    self.imported_by_key.get(&(kind, *gid))
                } else {
                    None
                }
            } else {
                None
            };
            if !has_local && imported_facts.is_none() {
                continue;
            }
            let (call_args, exp_term) = match (kind, obs) {
                (
                    DefinitionViewKind::Membership,
                    RootObservation::Membership {
                        element, set_args, ..
                    },
                ) => {
                    let mut a = set_args.clone();
                    a.push(element.clone());
                    (a, expected_lhs.clone())
                }
                (_, RootObservation::Membership { set_term, .. }) => {
                    (args.clone(), set_term.clone())
                }
                _ => (args.clone(), expected_lhs.clone()),
            };
            let Ok(exp_sc) = ctx.scoped_term(&exp_term) else {
                continue;
            };

            // 1. Local definition hypotheses (`ProofLocalDefinition` / `ProofLocalConstruction*`).
            if has_local {
                for &(outer_pos, lkind) in &self.local_views {
                    if lkind != kind {
                        continue;
                    }
                    if *work == 0 {
                        return Err(ObviousError::ResourceExhausted(
                            ObviousLimit::FocusedWorkLimit,
                        ));
                    }
                    *work -= 1;
                    let Some(hp) = self.local_hyp_proof(ctx, outer_pos) else {
                        continue;
                    };
                    if let Some(spec) =
                        specialize_view_proof(ctx, hp, kind, &call_args, &exp_sc, pool, conv_spent)?
                    {
                        results.push((kind, spec));
                    }
                }
            }

            // 2. Imported canonical definition views (only when `subject` is `Global(gid)` and `!local_only`).
            if let Some(facts) = imported_facts {
                for fact in facts {
                    if *work == 0 {
                        return Err(ObviousError::ResourceExhausted(
                            ObviousLimit::FocusedWorkLimit,
                        ));
                    }
                    *work -= 1;
                    let Some(imp_pf) = intern_import_proof(ctx, fact, cited_imports, auto_imports)
                    else {
                        continue;
                    };
                    if let Some(spec) = specialize_view_proof(
                        ctx, imp_pf, kind, &call_args, &exp_sc, pool, conv_spent,
                    )? {
                        results.push((kind, spec));
                    }
                }
            }
        }
        Ok(results)
    }

    /// Specialize any `Pointwise` or `Exact` canonical view for `gid(args)`.
    #[allow(clippy::too_many_arguments)]
    pub fn specialize_global_app(
        &self,
        ctx: &ProofContext<GlobalId>,
        gid: GlobalId,
        args: &[CanonicalTerm<GlobalId>],
        full_term: &CanonicalTerm<GlobalId>,
        auto_imports: &mut Option<&mut Vec<FrozenCheckedCore<GlobalId>>>,
        cited_imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
    ) -> Result<Vec<BuiltProof<GlobalId>>, ObviousError> {
        self.specialize_global_app_inner(
            ctx,
            gid,
            args,
            full_term,
            auto_imports,
            cited_imports,
            pool,
            conv_spent,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn specialize_global_app_inner(
        &self,
        ctx: &ProofContext<GlobalId>,
        gid: GlobalId,
        args: &[CanonicalTerm<GlobalId>],
        full_term: &CanonicalTerm<GlobalId>,
        auto_imports: &mut Option<&mut (impl crate::obvious::AutoImports + ?Sized)>,
        cited_imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
        pool: &mut ConversionPool,
        conv_spent: &mut u64,
    ) -> Result<Vec<BuiltProof<GlobalId>>, ObviousError> {
        let Ok(exp_sc) = ctx.scoped_term(full_term) else {
            return Ok(Vec::new());
        };
        let mut out = Vec::new();
        for kind in [DefinitionViewKind::Pointwise, DefinitionViewKind::Exact] {
            if let Some(facts) = self.imported_by_key.get(&(kind, gid)) {
                for fact in facts {
                    if let Some(imp_pf) =
                        intern_import_proof(ctx, fact, cited_imports, auto_imports)
                    {
                        if let Some(spec) = specialize_view_proof(
                            ctx, imp_pf, kind, args, &exp_sc, pool, conv_spent,
                        )? {
                            out.push(spec);
                        }
                    }
                }
            }
        }
        Ok(out)
    }
}

fn intern_import_proof(
    ctx: &ProofContext<GlobalId>,
    fact: &FrozenCheckedCore<GlobalId>,
    cited_imports: &[(ImportIx, FrozenCheckedCore<GlobalId>)],
    auto_imports: &mut Option<&mut (impl crate::obvious::AutoImports + ?Sized)>,
) -> Option<BuiltProof<GlobalId>> {
    if let Some((ix, existing)) = cited_imports.iter().find(|(_, f)| f == fact) {
        return Some(imported_proof(ctx, *ix, existing));
    }
    if let Some(buf) = auto_imports.as_deref_mut() {
        return Some(imported_proof(ctx, buf.intern_anonymous(fact), fact));
    }
    None
}

/// Core Haskell specialization (`Driver.hs:10580-10625`):
/// - `Pointwise` / `Membership`: instantiate outer `Forall` binders in *either* direct
///   application-spine order or any permuted binder order (resolved by `match_template_exactly`
///   against `expected_lhs`, e.g. `order_embedding`, `Membership` views with `∀x, A, B. x ∈ S(A, B)`!),
///   then (if more args remain after stripping all `Forall`s) finish via `Exact` congruence!
/// - `Exact`: apply **`equality_congruence_application_proof(cur, refl(arg))`** for each arg,
///   and beta-reduce the RHS when it exposes a beta redex (`(λA,R,H,f. ...) a r h f`)!
/// - Confirm `lhs` is convertible with `expected_lhs` via `is_convertible_checked`.
pub fn specialize_view_proof(
    ctx: &ProofContext<GlobalId>,
    proof: BuiltProof<GlobalId>,
    kind: DefinitionViewKind,
    args: &[CanonicalTerm<GlobalId>],
    expected_lhs: &ScopedCheckedCore<GlobalId>,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let orig_term = proof.statement().term();
    // Compute exact `Forall` binder instantiation order by matching the equation's `lhs`
    // against `expected_lhs` (supporting arbitrary binder permutations and partial pointwise +
    // trailing higher-order `Exact` arguments).
    let mut binder_tys: Vec<CoreType> = Vec::new();
    let mut inner = orig_term;
    while let CanonicalTerm::Forall(ty, body) = inner {
        binder_tys.push(ty.clone());
        inner = body.as_ref();
    }
    let ordered_args: Vec<CanonicalTerm<GlobalId>> = if binder_tys.is_empty() {
        args.to_vec()
    } else if let CanonicalTerm::Eq(_, eq_lhs, _) = inner {
        let mut cur_target = expected_lhs.term();
        let mut trailing: Vec<CanonicalTerm<GlobalId>> = Vec::new();
        let mut matched: Option<Vec<CanonicalTerm<GlobalId>>> = None;
        loop {
            let mut subst = vec![None; binder_tys.len()];
            let mut mwork = 4_096usize;
            if let Ok(true) = super::template::match_template_exactly(
                eq_lhs.as_ref(),
                cur_target,
                &binder_tys,
                &mut subst,
                &mut mwork,
                ObviousLimit::FocusedWorkLimit,
            ) {
                if subst.iter().all(Option::is_some) {
                    let mut out: Vec<CanonicalTerm<GlobalId>> =
                        subst.into_iter().map(Option::unwrap).collect();
                    trailing.reverse();
                    out.extend(trailing);
                    matched = Some(out);
                    break;
                }
            }
            if let CanonicalTerm::App(tf, ta) = cur_target {
                trailing.push(ta.as_ref().clone());
                cur_target = tf.as_ref();
            } else {
                break;
            }
        }
        match matched {
            Some(v) => v,
            None => args.to_vec(),
        }
    } else {
        args.to_vec()
    };

    let mut proof = proof;
    for arg in &ordered_args {
        let Ok(arg_sc) = ctx.scoped_term(arg) else {
            return Ok(None);
        };
        match (kind, proof.statement().term()) {
            (DefinitionViewKind::Exact, CanonicalTerm::Eq(CoreType::Arrow(_, _), _, _)) => {
                let Ok(refl) = equality_reflexivity_proof(arg_sc) else {
                    return Ok(None);
                };
                let Ok(next) = equality_congruence_application_proof(proof, refl) else {
                    return Ok(None);
                };
                proof = next;
            }
            (_, CanonicalTerm::Forall(_, _)) => {
                let Ok(next) = forall_elimination_proof(proof, arg_sc) else {
                    return Ok(None);
                };
                proof = next;
            }
            (_, CanonicalTerm::Eq(CoreType::Arrow(_, _), _, _)) => {
                // Handle partially pointwise + arrow-returning definitions seamlessly!
                let Ok(refl) = equality_reflexivity_proof(arg_sc) else {
                    return Ok(None);
                };
                let Ok(next) = equality_congruence_application_proof(proof, refl) else {
                    return Ok(None);
                };
                proof = next;
            }
            _ => return Ok(None),
        }
    }
    let Some((op_ty, lhs, rhs)) = split_scoped_equality(proof.statement()) else {
        return Ok(None);
    };
    if lhs != *expected_lhs
        && !is_convertible_checked(ctx.global_typing(), pool, conv_spent, &lhs, expected_lhs)?
    {
        return Ok(None);
    }
    // If `rhs` has a head beta-redex (e.g. `(λx,y. ...) a b` after `Exact` congruence), reduce it!
    let final_rhs =
        if let Some(red) = try_residualize_head(ctx.global_typing(), pool, conv_spent, &rhs)? {
            red
        } else {
            rhs.clone()
        };
    if lhs != *expected_lhs || final_rhs != rhs {
        let target_eq_term =
            CanonicalTerm::eq_term(op_ty, expected_lhs.term().clone(), final_rhs.term().clone());
        if let Ok(target_eq_sc) = ctx.scoped_term(&target_eq_term) {
            if let Some(conv) =
                try_convert_proof(ctx, pool, conv_spent, proof.clone(), &target_eq_sc)?
            {
                return Ok(Some(conv));
            }
        }
    }
    Ok(Some(proof))
}

/// Lift an equation `eq_pf : def_term = rhs` across an enclosing `RootObservation` to build
/// a proposition equality `orig_atom =_Prop unfolded_atom` (for `Predicate`, `Membership`,
/// `EqualityLeft`, `EqualityRight`, and `PredicateArgument`!).
pub fn lift_observation_prop_eq(
    ctx: &ProofContext<GlobalId>,
    obs: &RootObservation,
    kind: DefinitionViewKind,
    eq_pf: BuiltProof<GlobalId>,
) -> Option<BuiltProof<GlobalId>> {
    let (_, _, rhs_sc) = split_scoped_equality(eq_pf.statement())?;
    match obs {
        RootObservation::Predicate { .. } => Some(eq_pf),
        RootObservation::Membership { element, .. } => {
            if kind == DefinitionViewKind::Membership {
                return Some(eq_pf);
            }
            // Lift `S(args) = rhs` -> `(element ∈ S(args)) =_Prop (element ∈ rhs)`.
            let mem_e = ctx
                .scoped_term(&CanonicalTerm::app(
                    CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member),
                    element.clone(),
                ))
                .ok()?;
            let r_me = equality_reflexivity_proof(mem_e).ok()?;
            equality_congruence_application_proof(r_me, eq_pf).ok()
        }
        RootObservation::EqualityLeft {
            op_ty, other_side, ..
        } => {
            // `lhs = rhs` -> `(lhs = other) =_Prop (rhs = other)` via `(λx. x = other)` congruence?
            // Simpler: return `eq_pf` directly for callers handling `EqualityLeft` via `eq_trans`/`eq_sym`!
            let _ = (op_ty, other_side, rhs_sc);
            Some(eq_pf)
        }
        RootObservation::EqualityRight {
            op_ty, other_side, ..
        } => {
            let _ = (op_ty, other_side, rhs_sc);
            Some(eq_pf)
        }
        RootObservation::PredicateArgument {
            outer_atom,
            arg_index,
            ..
        } => {
            let (head, args) = outer_atom.application_spine();
            let head_sc = ctx.scoped_term(head).ok()?;
            let mut acc = equality_reflexivity_proof(head_sc).ok()?;
            for (i, arg) in args.iter().enumerate() {
                let step_eq = if i == *arg_index {
                    eq_pf.clone()
                } else {
                    let a_sc = ctx.scoped_term(arg).ok()?;
                    equality_reflexivity_proof(a_sc).ok()?
                };
                acc = equality_congruence_application_proof(acc, step_eq).ok()?;
            }
            Some(acc)
        }
    }
}

/// Apply `prop_eq : P =_Prop Q` (forward or reverse) to rewrite a `BuiltProof` of `P` (or `¬P`)
/// into `Q` (or `¬Q`).
pub fn transport_prop_proof(
    ctx: &ProofContext<GlobalId>,
    prop_eq: BuiltProof<GlobalId>,
    proof: BuiltProof<GlobalId>,
    negated: bool,
    pool: &mut ConversionPool,
    conv_spent: &mut u64,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    if !negated {
        return Ok(equality_modus_ponens_proof(prop_eq, proof).ok());
    }
    let Some((_, a_sc, b_sc)) = split_scoped_equality(prop_eq.statement()) else {
        return Ok(None);
    };
    let Ok(not_lam) = ctx.scoped_term(&CanonicalTerm::lam(
        CoreType::Prop,
        CanonicalTerm::not(CanonicalTerm::Bound(0)),
    )) else {
        return Ok(None);
    };
    let Ok(refl_lam) = equality_reflexivity_proof(not_lam) else {
        return Ok(None);
    };
    let Ok(app_eq) = equality_congruence_application_proof(refl_lam, prop_eq) else {
        return Ok(None);
    };
    let Ok(target_eq) = ctx.scoped_term(&CanonicalTerm::eq_term(
        CoreType::Prop,
        CanonicalTerm::not(a_sc.term().clone()),
        CanonicalTerm::not(b_sc.term().clone()),
    )) else {
        return Ok(None);
    };
    let Some(conv_eq) = try_convert_proof(ctx, pool, conv_spent, app_eq, &target_eq)? else {
        return Ok(None);
    };
    Ok(equality_modus_ponens_proof(conv_eq, proof).ok())
}
