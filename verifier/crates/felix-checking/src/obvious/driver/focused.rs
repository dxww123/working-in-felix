//! Ordered focused proof phases, including the exact refutation continuation.
use super::cooperative::{
    run_cooperative_refutation, run_fast_ground_probe, try_prove_by_local_cc,
};
use super::equality::{
    build_prop_ext, pointwise_equality, try_alias_normalized_backward_chain,
    try_argument_transport, try_direct_equality_view, try_membership_extensionality,
    try_structural_equality_with_bridge,
};
use super::evidence::{has_local_ground_eq_for, split_hyp_leaves_shallow};
use super::existentials::{
    try_existential_intro, try_open_supplied_existential, try_open_supplied_existential_min_score,
};
use super::rules::try_backward_chain;
use super::unfolding::{
    try_focused_unfold_goal, try_focused_unfold_hypothesis, try_relevant_hyp_unfold_cc,
    HypUnfoldMode,
};
use super::*;

/// One recursive obligation. All phases borrow the same driver to preserve
/// the original spent work, active assumptions and definition requirements.
#[derive(Clone, Copy)]
struct Focus<'a> {
    ctx: &'a ProofContext<GlobalId>,
    goal: &'a ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
}

/// Later phases resume only the work the cooperative pass actually deferred.
#[derive(Default)]
struct Deferred {
    goal_unfold_attempted: bool,
    skipped_irrelevant_refut: bool,
    refut_hit_slice: bool,
    fallback_hypothesis_unfolded: bool,
}

type Step = Result<Option<BuiltProof<GlobalId>>, ObviousError>;

pub(super) fn prove_focused_body(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    let focus = Focus {
        ctx,
        goal,
        depth,
        rec_depth,
        allow_refutation,
        require_canon,
    };
    // These invertible rules own the entire continuation, including failure.
    if matches!(
        goal.term(),
        CanonicalTerm::Forall(..) | CanonicalTerm::Imp(..)
    ) {
        return focus.introduce_binders(st);
    }
    if let Some(inner) = split_scoped_negation(goal) {
        return focus.introduce_negation(st, inner);
    }
    if let Some(proof) = focus.introduce_goal(st)? {
        return Ok(Some(proof));
    }
    if let Some(proof) = focus.probe_rules(st)? {
        return Ok(Some(proof));
    }
    let mut deferred = Deferred::default();
    if let Some(proof) = focus.initial_refutation(st, &mut deferred)? {
        return Ok(Some(proof));
    }
    if let Some(proof) = focus.try_disjunction(st)? {
        return Ok(Some(proof));
    }
    if let Some(proof) = focus.expand_and_open(st, &mut deferred)? {
        return Ok(Some(proof));
    }
    focus.finish(st, &deferred)
}

impl Focus<'_> {
    fn introduce_binders(self, st: &mut DriverState<'_>) -> Step {
        let Self {
            ctx,
            goal,
            depth,
            rec_depth,
            allow_refutation,
            require_canon,
        } = self;
        // 3. Structural focused goal introductions (invertible rules FIRST!).
        // 3a/3b. Iteratively peel consecutive leading `Forall` (`Set`, `Prop`, `Arrow`) and
        //        `Imp` binders in ONE stack frame so deep telescopes (e.g. 1,200 nested `→` on a
        //        512 KiB Windows Debug stack) never overflow the call stack.
        enum GoalTelStep {
            Forall(ProofContext<GlobalId>, CoreType),
            Imp(ScopedCheckedCore<GlobalId>),
        }
        let mut cur_ctx = ctx.clone();
        let mut cur_goal = goal.clone();
        let mut steps: Vec<GoalTelStep> = Vec::new();
        let is_outer_forall = matches!(goal.term(), CanonicalTerm::Forall(_, _));
        loop {
            if let Some((ty, body)) = open_scoped_forall(&cur_goal) {
                st.charge_focused()?;
                let parent = cur_ctx.clone();
                cur_ctx = cur_ctx.extend_binder(ty.clone());
                steps.push(GoalTelStep::Forall(parent, ty));
                cur_goal = body;
            } else if let Some((prem, concl)) = open_scoped_implication(&cur_goal) {
                st.charge_focused()?;
                cur_ctx = cur_ctx.extend_hypothesis(prem.clone());
                steps.push(GoalTelStep::Imp(prem));
                cur_goal = concl;
            } else {
                break;
            }
        }
        let saved = st.auto_len();
        if let Some(body_p) = prove_focused(
            st,
            &cur_ctx,
            &cur_goal,
            depth,
            rec_depth + 1,
            allow_refutation,
            require_canon,
        )? {
            let wrapped = steps
                .into_iter()
                .rev()
                .try_fold(body_p, |acc, step| match step {
                    GoalTelStep::Forall(parent, ty) => forall_introduction_proof(&parent, ty, acc),
                    GoalTelStep::Imp(prem) => implication_introduction_proof(prem, acc),
                });
            if let Ok(p) = wrapped {
                return Ok(Some(p));
            }
        }
        st.truncate_auto(saved);
        // Fallback: maybe a cited theorem closes a universal goal directly!
        if is_outer_forall && depth > 0 {
            if let Some(p) = try_backward_chain(st, ctx, goal, depth, rec_depth, require_canon)? {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }

    fn introduce_negation(
        self,
        st: &mut DriverState<'_>,
        inner: ScopedCheckedCore<GlobalId>,
    ) -> Step {
        let Self {
            ctx,
            goal,
            depth,
            rec_depth,
            allow_refutation,
            require_canon,
        } = self;
        // 3d. Negation: `¬A` -> assume `A` and prove `⊥` (unless directly matched by backward chain).
        //     Note: we do NOT also run `run_cooperative_refutation` on `¬A` here because `F(¬A)` alpha-
        //     reduces directly to `T(A)` — running it both here and on `(ctx, A ⊢ ⊥)` ran the exact same
        //     full 4,096-branch tableau twice on every failing negation (`order/finite.tex`!).
        // First try focused backward chaining directly on `¬inner` (e.g. `⋂F ≠ ∅` from
        // `∀F. ... → ⋂F ≠ ∅` in `fip_of_subset`, `y ∉ ...` in `well_founded_iff`!).
        if depth > 0 {
            if let Some(p) = try_backward_chain(st, ctx, goal, depth, rec_depth, require_canon)? {
                return Ok(Some(p));
            }
            if let Some(p) =
                try_alias_normalized_backward_chain(st, ctx, goal, depth, rec_depth, require_canon)?
            {
                return Ok(Some(p));
            }
        }
        let ext = ctx.extend_hypothesis(inner.clone());
        let falsum = felix_core::falsum_scoped_core(ctx.types().clone());
        let saved = st.auto_len();
        if let Some(bot) = prove_focused(
            st,
            &ext,
            &falsum,
            depth,
            rec_depth + 1,
            allow_refutation,
            require_canon,
        )? {
            if let Ok(p) = negation_introduction_proof(ctx, inner, bot) {
                return Ok(Some(p));
            }
        }
        st.truncate_auto(saved);
        if depth > 0 && !st.defs.is_empty() && st.hyp_unfolds_rem > 0 {
            if let Some(p) = try_focused_unfold_hypothesis(
                st,
                ctx,
                goal,
                depth,
                rec_depth,
                allow_refutation,
                require_canon,
                HypUnfoldMode::All,
            )?
            .0
            {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }

    fn introduce_goal(self, st: &mut DriverState<'_>) -> Step {
        let Self {
            ctx,
            goal,
            depth,
            rec_depth,
            allow_refutation,
            require_canon,
        } = self;
        // 3c. Conjunction: `A ∧ B` — iterative stack-safe flat splitting!
        if matches!(goal.term(), CanonicalTerm::And(_, _)) {
            // First check if a single cited theorem proves the whole conjunction directly.
            if depth > 0 {
                if let Some(p) = try_backward_chain(st, ctx, goal, depth, rec_depth, require_canon)?
                {
                    return Ok(Some(p));
                }
            }
            if let Some(p) = prove_conjunction_iterative(
                st,
                ctx,
                goal,
                depth,
                rec_depth,
                allow_refutation,
                require_canon,
            )? {
                return Ok(Some(p));
            }
            // If any conjunct depends on opening a shared `∃x. ...` hypothesis, fall through to step 6!
        }

        // 3e. Equality goals (`Prop`, `Arrow`, `Set`).
        if let Some((op_ty, lhs, rhs)) = split_scoped_equality(goal) {
            // Try fast direct symmetric hypothesis / import equality or canonical definition view first!
            if let Some(p) =
                try_direct_equality_view(st, ctx, goal, &op_ty, &lhs, &rhs, require_canon)?
            {
                return Ok(Some(p));
            }
            // `Prop` equality (`A =_Prop B`): try backward chain / refutation first, then `PropositionalExtensionality`!
            if op_ty == CoreType::Prop {
                if depth > 0 {
                    if let Some(p) =
                        try_backward_chain(st, ctx, goal, depth, rec_depth, require_canon)?
                    {
                        return Ok(Some(p));
                    }
                }
                let saved = st.auto_len();
                let ctx_l = ctx.extend_hypothesis(lhs.clone());
                if let Some(pr) = prove_focused(
                    st,
                    &ctx_l,
                    &rhs,
                    depth,
                    rec_depth + 1,
                    allow_refutation,
                    false,
                )? {
                    let ctx_r = ctx.extend_hypothesis(rhs.clone());
                    if let Some(pl) = prove_focused(
                        st,
                        &ctx_r,
                        &lhs,
                        depth,
                        rec_depth + 1,
                        allow_refutation,
                        false,
                    )? {
                        if let (Ok(ilr), Ok(irl)) = (
                            implication_introduction_proof(lhs.clone(), pr),
                            implication_introduction_proof(rhs.clone(), pl),
                        ) {
                            if let Some(pext) =
                                build_prop_ext(ctx, lhs.clone(), rhs.clone(), ilr, irl)
                            {
                                if st.proof_satisfies_requirement(ctx, &pext, require_canon) {
                                    return Ok(Some(pext));
                                }
                                st.saw_non_canonical_proof = true;
                            }
                        }
                    }
                }
                st.truncate_auto(saved);
            }
            if depth > 0 && matches!(op_ty, CoreType::Arrow(..)) {
                let saved = st.auto_len();
                if let Some(proof) = pointwise_equality(st, ctx, goal, |st, ext, target| {
                    prove_focused(
                        st,
                        ext,
                        target,
                        depth - 1,
                        rec_depth + 1,
                        allow_refutation,
                        require_canon,
                    )
                })? {
                    return Ok(Some(proof));
                }
                st.truncate_auto(saved);
            }
        }

        // 3f. Fast zero-split local alpha + congruence-closure BEFORE backward chaining:
        //     immediately discharges equality transports like `u = sup(P, B), sup(P, B) ≤ s ⊢ u ≤ s`
        //     without recursively chaining through `∀b ∈ B. b ≤ s`. Skips allocation when no
        //     `Eq`, `Falsum` or contradictory ground literal is present. Preserves `st.best_failure`.
        if !allow_refutation || !st.defs.is_empty() || !ctx.hypotheses().is_empty() {
            if let Some(p) = try_prove_by_local_cc(st, ctx, goal, require_canon)? {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }

    fn probe_rules(self, st: &mut DriverState<'_>) -> Step {
        let Self {
            ctx,
            goal,
            depth,
            rec_depth,
            allow_refutation,
            require_canon,
        } = self;
        // 3g. Fast zero-refutation hinted-only `ExistingWitnesses` probe for `∃x:τ. B` BEFORE
        //     `try_backward_chain` (`Driver.hs:6178`: `FocusedWitness` precedes `FocusedTheorem`!):
        //     immediately proves `∃r. A(r) ∧ B(r) ∧ C(r) ∧ D(r)` from direct local witness `w`
        //     (without letting backward chaining recurse into an induction set schema `x ∈ C → ... → ∃r`
        //     and burn all 32 `witness_attempts_rem` as in `monoid_fold_extract_value`!), and proves
        //     `subgroup_cover_family_inhabited` via `carrier[G]` in microseconds. Fixed to
        //     `allow_refutation = false` so speculative witnesses (`l = suc(∅)` in
        //     `natural_zero_or_successor`) never trigger heavy refutation before Step 5!
        if let Some((w_ty, body_sc)) = open_scoped_exists(goal) {
            if depth > 0 && st.witness_attempts_rem > 0 && st.witness_prefix_cap > 0 {
                let saved_auto = st.auto_len();
                let saved_bf = st.best_failure.clone();
                let mut fast_tried = Vec::new();
                let slice = BudgetSlice {
                    focused: Some(4_096.min(st.focused_work / 2).max(1)),
                    refutation: Some(8_192),
                    pool: Some(100_000.min(st.pool.amount() / 2).max(1)),
                    witnesses: Some(4),
                    existentials: Some(0),
                    hyp_unfolds: Some(1),
                    truncate_guards: true,
                    ..Default::default()
                };
                let probe = st.with_budget_slice(slice, |st| {
                    try_existential_intro(
                        st,
                        ctx,
                        goal,
                        &w_ty,
                        &body_sc,
                        depth,
                        rec_depth,
                        false,
                        require_canon,
                        true,
                        &mut fast_tried,
                    )
                });
                match probe {
                    Ok(Some(p)) => return Ok(Some(p)),
                    Err(e) if st.is_global_exhaustion(&e) => return Err(e),
                    Ok(None) | Err(ObviousError::ResourceExhausted(_)) => {
                        st.best_failure = saved_bf;
                        st.truncate_auto(saved_auto);
                    }
                    Err(e) => return Err(e),
                }
            }
        }

        // 4. Focused backward chaining against active hypotheses & cited imports
        //    (including extended rule projection, eta-spine HO slots, and `ExistingPremiseQueries(2)`!).
        if depth > 0 {
            if let Some(p) = try_backward_chain(st, ctx, goal, depth, rec_depth, require_canon)? {
                return Ok(Some(p));
            }
            if let Some(p) =
                try_alias_normalized_backward_chain(st, ctx, goal, depth, rec_depth, require_canon)?
            {
                return Ok(Some(p));
            }
        }

        // 4b. Haskell `FocusedArgumentTransport` (`Driver.hs:6184, 9698-9723`):
        //     when `goal` is `App(pred, Bound(ix))` (covering `finite(G)`, `e ∈ f`, `D ∈ Q`, etc.,
        //     including theorem-header `Let f = ...` `ProofAssumption` equalities!), expose the named
        //     argument through any active equality `Bound(ix) = other` via a single predicate-argument
        //     congruence step (`allow_refutation = false` fast probe before launching full refutation!).
        if depth > 0
            && matches!(
                goal.term(),
                CanonicalTerm::App(_, arg)
                    if matches!(arg.as_ref(), CanonicalTerm::Bound(_))
                        || (matches!(arg.as_ref(), CanonicalTerm::App(_, _))
                            && (!st.cited_imports.is_empty()
                                || has_local_ground_eq_for(ctx, arg.as_ref())))
            )
        {
            let saved_auto = st.auto_len();
            let saved_bf = st.best_failure.clone();
            let res = st.with_budget_slice(
                BudgetSlice {
                    focused: Some(4_096.min(st.focused_work / 2).max(1)),
                    refutation: Some(8_192),
                    pool: Some(100_000.min(st.pool.amount() / 2).max(1)),
                    witnesses: Some(4),
                    existentials: Some(0),
                    hyp_unfolds: Some(1),
                    truncate_guards: true,
                    ..Default::default()
                },
                |st| {
                    try_argument_transport(
                        st,
                        ctx,
                        goal,
                        depth,
                        rec_depth,
                        false,
                        require_canon,
                        false,
                    )
                },
            );
            match res {
                Ok(Some(p)) => return Ok(Some(p)),
                Err(e) if st.is_global_exhaustion(&e) => return Err(e),
                Ok(None) | Err(ObviousError::ResourceExhausted(_)) => {
                    st.best_failure = saved_bf;
                    st.truncate_auto(saved_auto);
                }
                Err(e) => return Err(e),
            }
        }

        // 4c. Higher-order `FocusedStructuralEquality` + 1-step hypothesis/cited equality endpoint
        //     bridge (AFTER Step 3f local CC and Step 4 `try_backward_chain`, so explicitly cited
        //     extensionality lemmas such as `logical_graph_on_domain_extensional` always fire first
        //     without burning endpoint applications on speculative congruence!).
        if depth > 0 {
            if let Some((op_ty, lhs, rhs)) = split_scoped_equality(goal) {
                if let Some(p) = try_structural_equality_with_bridge(
                    st,
                    ctx,
                    &op_ty,
                    &lhs,
                    &rhs,
                    depth,
                    rec_depth,
                    allow_refutation,
                    require_canon,
                )? {
                    return Ok(Some(p));
                }
            }
        }

        // 4d. Fast zero-refutation probe unfolding local `Let P = λ...` predicate-variable
        //     hypotheses (`P(r)` / `¬P(r)`) BEFORE Step 5 refutation & Step 6 disjunction splitting:
        //     closes induction-step conclusions like `P(r) ⊢ A ∨ B` (e.g. `surreal_add_left_interpolation`)
        //     in microseconds instead of expanding unrelated imported definitions in the tableau.
        if depth > 1
            && rec_depth <= 2
            && !st.defs.local_views.is_empty()
            && st.hyp_unfolds_rem > 0
            && ctx.hypotheses().iter().any(|h| {
                let core = match h.term() {
                    CanonicalTerm::Not(inner) => inner.as_ref(),
                    other => other,
                };
                matches!(core, CanonicalTerm::App(_, _))
                    && matches!(core.application_spine().0, CanonicalTerm::Bound(_))
            })
        {
            let saved_auto = st.auto_len();
            let saved_bf = st.best_failure.clone();
            let probe = st.with_budget_slice(
                BudgetSlice {
                    focused: Some(2_048.min(st.focused_work / 2).max(1)),
                    refutation: Some(8_192),
                    pool: Some(200_000.min(st.pool.amount() / 2).max(1)),
                    witnesses: Some(0),
                    premise_queries: Some(0),
                    existentials: Some(0),
                    hyp_unfolds: Some(1),
                    truncate_guards: true,
                    ..Default::default()
                },
                |st| {
                    try_focused_unfold_hypothesis(
                        st,
                        ctx,
                        goal,
                        depth.min(4),
                        rec_depth,
                        false,
                        require_canon,
                        HypUnfoldMode::LocalOnly,
                    )
                },
            );
            match probe {
                Ok((Some(p), _)) => return Ok(Some(p)),
                Err(e) if st.is_global_exhaustion(&e) => return Err(e),
                Ok((None, _)) | Err(ObviousError::ResourceExhausted(_)) => {
                    st.best_failure = saved_bf;
                    st.truncate_auto(saved_auto);
                }
                Err(e) => return Err(e),
            }
        }
        Ok(None)
    }

    fn initial_refutation(self, st: &mut DriverState<'_>, deferred: &mut Deferred) -> Step {
        let Self {
            ctx,
            goal,
            depth,
            rec_depth,
            allow_refutation,
            require_canon,
        } = self;
        // 5. Phase 2 cooperative certified `RefutationSession` (with lazy canonical definition view
        //    injection via `resume_with_input`!).
        //    When `goal` itself is a defined `Predicate` or `Membership` atom (e.g. `orderEmbedding(...)`),
        //    first run a tiny ground refutation probe (`branch<=64, rule<=256, work<=32_768`, NO def
        //    publishing) to close immediate disjunctions/CC (`P ∨ Q, ¬Q ⊢ P`), then unfold `goal` via
        //    `try_focused_unfold_goal` BEFORE unleashing the full 4,096-branch / 10,000-rule refutation
        //    on the un-opened predicate (so `∀`/`∧` inside `order_embedding` don't starve `id_apply`!).
        if allow_refutation {
            let can_unfold_goal = depth > 0
                && !st.defs.is_empty()
                && !st.goal_already_unfolded(ctx.types().len(), goal.term())?;
            let is_cited_def_global = |g: GlobalId| -> bool {
                st.cited_imports.is_empty()
                    || st.cited_imports.iter().any(|(_, f)| {
                        st.defs.canonical_import_terms.contains(f.term()) && {
                            let k = crate::obvious::definitions::classify_definition_view_kind(
                                f.term(),
                            );
                            crate::obvious::definitions::view_subject_global(k, f.term()) == Some(g)
                        }
                    })
            };
            let local_def_matches_cited = |bound_ix: usize| -> bool {
                if st.defs.local_views.is_empty() {
                    return false;
                }
                if st.cited_imports.is_empty() {
                    return true;
                }
                let total = ctx.hypotheses().len();
                st.defs.local_views.iter().any(|&(outer_pos, _)| {
                    if outer_pos >= total {
                        return false;
                    }
                    let h_ix = total - 1 - outer_pos;
                    let Some(hyp) = ctx.hypotheses().get(h_ix) else {
                        return false;
                    };
                    if let CanonicalTerm::Eq(_, l, r) = hyp.term() {
                        if **l == CanonicalTerm::Bound(bound_ix) {
                            if let CanonicalTerm::Global(g) = r.application_spine().0 {
                                return is_cited_def_global(*g);
                            }
                        }
                    }
                    false
                })
            };
            let has_pred_or_mem_def = can_unfold_goal
                && observe_proposition_roots(goal.term())
                    .iter()
                    .any(|obs| match obs {
                        RootObservation::Predicate {
                            negated: false,
                            subject,
                            ..
                        } => match subject {
                            CanonicalTerm::Global(g) => {
                                st.defs.has_global(*g) && is_cited_def_global(*g)
                            }
                            CanonicalTerm::Bound(ix) => local_def_matches_cited(*ix),
                            _ => false,
                        },
                        RootObservation::Membership {
                            negated: false,
                            set_subject,
                            ..
                        } => match set_subject {
                            CanonicalTerm::Global(g) => {
                                st.defs.has_global(*g) && is_cited_def_global(*g)
                            }
                            CanonicalTerm::Bound(ix) => local_def_matches_cited(*ix),
                            _ => false,
                        },
                        _ => false,
                    });
            if has_pred_or_mem_def {
                if let Some(p) = run_fast_ground_probe(st, ctx, goal, require_canon)? {
                    return Ok(Some(p));
                }
                deferred.goal_unfold_attempted = true;
                if let Some(p) =
                    try_focused_unfold_goal(st, ctx, goal, depth, rec_depth, allow_refutation)?
                {
                    if st.proof_satisfies_requirement(ctx, &p, require_canon) {
                        return Ok(Some(p));
                    }
                    st.saw_non_canonical_proof = true;
                }
            }
            // When `goal == ⊥` or `goal == ∃...` and an active supplied existential is already present
            // (e.g. `G is inhabited, G = ∅, emptyset ⊢ ⊥` in `order/finite.tex`), run a fast ground probe
            // first and try opening the top-ranked *exact-match* existential (`score >= 200`) BEFORE
            // full multi-round definition publishing.
            if matches!(
                goal.term(),
                CanonicalTerm::Falsum | CanonicalTerm::Exists(_, _)
            ) && depth > 0
                && st.existential_openings_rem > 0
            {
                if let Some(p) = run_fast_ground_probe(st, ctx, goal, require_canon)? {
                    return Ok(Some(p));
                }
                if let Some(p) = try_open_supplied_existential_min_score(
                    st,
                    ctx,
                    goal,
                    depth,
                    rec_depth,
                    allow_refutation,
                    require_canon,
                    200,
                )? {
                    return Ok(Some(p));
                }
            }
            let has_later_focused = depth > 0
                && (matches!(goal.term(), CanonicalTerm::Or(_, _))
                    || (!deferred.goal_unfold_attempted && !st.defs.is_empty())
                    || (depth > 1 && !st.defs.is_empty() && st.hyp_unfolds_rem > 0)
                    || st.existential_openings_rem > 0);
            if has_later_focused && st.refutation_work >= 2 {
                let saved_auto = st.auto_len();
                let saved_bf = st.best_failure.clone();
                let slice_rw = (st.refutation_work / 2).max(1);
                let res = st.with_budget_slice(
                    BudgetSlice {
                        refutation: Some(slice_rw),
                        ..Default::default()
                    },
                    |st| run_cooperative_refutation(st, ctx, goal, require_canon, false, depth > 0),
                );
                match res {
                    Ok((Some(p), _)) => return Ok(Some(p)),
                    Ok((None, skipped_irr)) => deferred.skipped_irrelevant_refut = skipped_irr,
                    Err(e @ ObviousError::ResourceExhausted(ObviousLimit::RefutationWorkLimit))
                        if !st.is_global_exhaustion(&e) =>
                    {
                        deferred.refut_hit_slice = true;
                        st.best_failure = saved_bf;
                        st.truncate_auto(saved_auto);
                    }
                    Err(e) => return Err(e),
                }
            } else {
                let (refut_pf, skipped_irr) =
                    run_cooperative_refutation(st, ctx, goal, require_canon, false, depth > 0)?;
                if let Some(p) = refut_pf {
                    return Ok(Some(p));
                }
                deferred.skipped_irrelevant_refut = skipped_irr;
            }
        }
        Ok(None)
    }

    fn try_disjunction(self, st: &mut DriverState<'_>) -> Step {
        let Self {
            ctx,
            goal,
            depth,
            rec_depth,
            allow_refutation,
            require_canon,
        } = self;
        // 6. Fair focused `Disjunction` left/right (for cases needing quantifiers/existentials inside
        //    branch, e.g. `edm_forbidden_set_iff`!). Mirrors Haskell's cooperative schedule:
        //    (a) prefer a disjunct whose negation is NOT already directly assumed;
        //    (b) run a fast zero-refutation, zero-unfold probe on BOTH branches first;
        //    (c) slice `first`'s witness & focused work fairly so an unprovable left branch never
        //        starves a provable right branch (always deducting actual spend!).
        if let Some((gl, gr)) = split_scoped_disjunction(goal) {
            if depth > 0 {
                let is_directly_refuted = |branch: &ScopedCheckedCore<GlobalId>| -> bool {
                    let neg_b = CanonicalTerm::not(branch.term().clone());
                    ctx.hypotheses().iter().any(|h| {
                        split_hyp_leaves_shallow(h.term(), 16).into_iter().any(|hl| {
                            *hl == neg_b
                                || matches!(branch.term(), CanonicalTerm::Not(inner) if hl == inner.as_ref())
                        })
                    })
                };
                let flip = is_directly_refuted(&gl) && !is_directly_refuted(&gr);
                let ordered: [(&ScopedCheckedCore<GlobalId>, bool); 2] = if flip {
                    [(&gr, false), (&gl, true)]
                } else {
                    [(&gl, true), (&gr, false)]
                };
                // (b) Fast zero-refutation, zero-hyp-unfold probe on both branches.
                for &(branch, is_left) in &ordered {
                    let saved = st.auto_len();
                    let saved_bf = st.best_failure.clone();
                    let probe = st.with_budget_slice(
                        BudgetSlice {
                            focused: Some(4_096),
                            refutation: Some(8_192),
                            pool: Some(100_000),
                            witnesses: Some(4),
                            existentials: Some(0),
                            hyp_unfolds: Some(0),
                            truncate_guards: true,
                            ..Default::default()
                        },
                        |st| {
                            prove_focused(
                                st,
                                ctx,
                                branch,
                                (depth - 1).min(4),
                                rec_depth + 1,
                                false,
                                require_canon,
                            )
                        },
                    );
                    match probe {
                        Ok(Some(pb)) => {
                            let built = if is_left {
                                disjunction_left_proof(ctx, pb, gr.clone())
                            } else {
                                disjunction_right_proof(ctx, gl.clone(), pb)
                            };
                            if let Ok(p) = built {
                                return Ok(Some(p));
                            }
                        }
                        // Only abort on global pool/work exhaustion, not slice-local cap (`R15-G3-P2-3`).
                        Err(e) if st.is_global_exhaustion(&e) => return Err(e),
                        Ok(None) | Err(ObviousError::ResourceExhausted(_)) => {}
                        Err(e) => return Err(e),
                    }
                    st.best_failure = saved_bf;
                    st.truncate_auto(saved);
                }
                // (c) Full fallback pass with fair share of witness & focused budget for `ordered[0]`.
                for (idx, &(branch, is_left)) in ordered.iter().enumerate() {
                    let saved = st.auto_len();
                    let slice_wit = if idx == 0 && st.witness_attempts_rem >= 2 {
                        Some(st.witness_attempts_rem - st.witness_attempts_rem / 2)
                    } else {
                        None
                    };
                    let slice_fw = if idx == 0 && st.focused_work >= 2 {
                        Some(st.focused_work / 2)
                    } else {
                        None
                    };
                    let slice_rw = if idx == 0 && allow_refutation && st.refutation_work >= 2 {
                        Some(st.refutation_work / 2)
                    } else {
                        None
                    };
                    let slice_pool = if idx == 0 && st.pool.amount() >= 2 {
                        Some(st.pool.amount() / 2)
                    } else {
                        None
                    };
                    let res = st.with_budget_slice(
                        BudgetSlice {
                            focused: slice_fw,
                            refutation: slice_rw,
                            pool: slice_pool,
                            witnesses: slice_wit,
                            truncate_guards: true,
                            ..Default::default()
                        },
                        |st| {
                            prove_focused(
                                st,
                                ctx,
                                branch,
                                depth - 1,
                                rec_depth + 1,
                                allow_refutation,
                                require_canon,
                            )
                        },
                    );
                    match res {
                        Ok(Some(pb)) => {
                            let built = if is_left {
                                disjunction_left_proof(ctx, pb, gr.clone())
                            } else {
                                disjunction_right_proof(ctx, gl.clone(), pb)
                            };
                            if let Ok(p) = built {
                                return Ok(Some(p));
                            }
                        }
                        Err(e) if st.is_global_exhaustion(&e) => return Err(e),
                        Err(ObviousError::ResourceExhausted(_)) if idx == 0 => {}
                        Ok(None) => {}
                        Err(e) => return Err(e),
                    }
                    st.truncate_auto(saved);
                }
            }
        }
        Ok(None)
    }

    fn expand_and_open(self, st: &mut DriverState<'_>, deferred: &mut Deferred) -> Step {
        let Self {
            ctx,
            goal,
            depth,
            rec_depth,
            allow_refutation,
            require_canon,
        } = self;
        // 8. `MembershipExtensionality(1)` (`Driver.hs:10999-11024`): ONLY when a supplied/cited
        //    fact literally matches `∀A, B:Set. (∀x:Set. x ∈ A → x ∈ B) → (∀x:Set. x ∈ B → x ∈ A) → A = B`!
        //    NEVER injects `FoundationAxiomTag::SetExtensionality` implicitly!
        if depth > 0 && st.extensionality_rem > 0 {
            if let Some((CoreType::Set, lhs, rhs)) = split_scoped_equality(goal) {
                if let Some(p) = try_membership_extensionality(
                    st,
                    ctx,
                    &lhs,
                    &rhs,
                    depth,
                    rec_depth,
                    allow_refutation,
                    require_canon,
                )? {
                    return Ok(Some(p));
                }
            }
        }

        // 8b. Phase 2 `FocusedArgumentTransport` fallback (non-`Bound` targets only, when Step 5 did not
        //     close `App(pred, Bound(ix))` directly).
        if allow_refutation
            && depth > 0
            && matches!(
                goal.term(),
                CanonicalTerm::App(_, arg) if matches!(arg.as_ref(), CanonicalTerm::Bound(_))
            )
        {
            if let Some(p) =
                try_argument_transport(st, ctx, goal, depth, rec_depth, true, require_canon, true)?
            {
                return Ok(Some(p));
            }
        }

        // 8c. Haskell `FocusedLocalFacts` (`Driver.hs:6189`): unfold hypotheses governed by *local*
        //     `Let` definitions (`P(k)`, `y ∈ L`) BEFORE `FocusedGoalDefinitions` (`surreal(y)` in
        //     `surreal_reciprocal_approximation_invariant`!) so recursive imported predicates on `goal`
        //     never starve trivial local-predicate projection.
        if depth > 0 && !st.defs.is_empty() && !st.defs.local_views.is_empty() {
            if let Some(p) = try_focused_unfold_hypothesis(
                st,
                ctx,
                goal,
                depth,
                rec_depth,
                allow_refutation,
                require_canon,
                HypUnfoldMode::LocalOnly,
            )?
            .0
            {
                return Ok(Some(p));
            }
        }

        // 8d. Fast 1-step goal-relevant hypothesis unfold + local CC BEFORE unfolding uncited goals:
        //     only triggered when `goal` itself actually has an unfoldable definition in `st.defs`
        //     (otherwise Step 10 runs immediately next with zero extra overhead!). Closes e.g.
        //     `f ∈ funs(U, carrier[N]) ⊢ dom(f) ⊆ carrier[M]` without unfolding `subseteq`/`funs`/`dom`.
        if !allow_refutation
            && !deferred.goal_unfold_attempted
            && depth > 1
            && rec_depth <= 4
            && !st.defs.is_empty()
            && !matches!(goal.term(), CanonicalTerm::Falsum | CanonicalTerm::Truth)
            && observe_proposition_roots(goal.term())
                .iter()
                .any(|obs| match obs {
                    RootObservation::Predicate { subject, .. } => match subject {
                        CanonicalTerm::Global(g) => st.defs.has_global(*g),
                        CanonicalTerm::Bound(_) => !st.defs.local_views.is_empty(),
                        _ => false,
                    },
                    RootObservation::Membership { set_subject, .. } => match set_subject {
                        CanonicalTerm::Global(g) => st.defs.has_global(*g),
                        CanonicalTerm::Bound(_) => !st.defs.local_views.is_empty(),
                        _ => false,
                    },
                    _ => false,
                })
        {
            if let Some(p) = try_relevant_hyp_unfold_cc(st, ctx, goal, require_canon)? {
                return Ok(Some(p));
            }
        }

        // 9. Focused goal unfolding via `DefinitionCatalogue` (all 5 `RootObservation` slots:
        //    `Predicate`, `Membership`, `EqualityLeft`, `EqualityRight`, `PredicateArgument`),
        //    exposing quantifiers/conjunctions/existentials inside the unfolded definiens!
        if !deferred.goal_unfold_attempted
            && depth > 0
            && !st.defs.is_empty()
            && !st.goal_already_unfolded(ctx.types().len(), goal.term())?
        {
            if let Some(p) =
                try_focused_unfold_goal(st, ctx, goal, depth, rec_depth, allow_refutation)?
            {
                if st.proof_satisfies_requirement(ctx, &p, require_canon) {
                    return Ok(Some(p));
                }
                st.saw_non_canonical_proof = true;
            }
        }

        // 10a. Goal/citation-relevant hypothesis unfolding BEFORE spending the tight request-wide
        //      `SuppliedExistentials(2)` allowance (so relevant non-existential conjuncts like
        //      `right_unique(g)` close without starving sibling conjuncts like `relation(g)`, while
        //      unrelated ambient hypotheses like `ring(R)` wait until after existential opening!).
        let mut try_unfold_all_hyps = false;
        if depth > 0 && !st.defs.is_empty() {
            let (pf, had_skipped) = try_focused_unfold_hypothesis(
                st,
                ctx,
                goal,
                depth,
                rec_depth,
                allow_refutation,
                require_canon,
                HypUnfoldMode::RelevantOnly,
            )?;
            if let Some(p) = pf {
                return Ok(Some(p));
            }
            try_unfold_all_hyps = had_skipped;
        }

        // 11. `SuppliedExistentials(2)`: left-invertible opening of active existential hypotheses
        //     `∃x:τ. P(x)` (ranked by relevance to `goal` modulo active local ground equalities!)
        //     BEFORE unfolding unrelated ambient hypotheses or guessing unhinted witnesses, so newly
        //     opened witnesses are visible immediately without flooding CC with unrelated struct axioms.
        if depth > 0 && st.existential_openings_rem > 0 {
            if let Some(p) = try_open_supplied_existential(
                st,
                ctx,
                goal,
                depth,
                rec_depth,
                allow_refutation,
                require_canon,
            )? {
                return Ok(Some(p));
            }
        }

        // 10b. Fallback hypothesis unfolding including zero-relevance (`sc == 0`) hypotheses (e.g.
        //      contradiction hidden inside an ambient hypothesis not sharing symbols with `goal`).
        if try_unfold_all_hyps && depth > 0 && !st.defs.is_empty() {
            let (pf, unfolded_any) = try_focused_unfold_hypothesis(
                st,
                ctx,
                goal,
                depth,
                rec_depth,
                allow_refutation,
                require_canon,
                HypUnfoldMode::All,
            )?;
            deferred.fallback_hypothesis_unfolded = unfolded_any;
            if let Some(p) = pf {
                return Ok(Some(p));
            }
        }

        // 12. Remaining `ExistingWitnesses(4, 32)` candidates (ambient binders & ground subterms)
        //     for `∃x:τ. B`, strictly counting `witness_tried_so_far.len()` against `witness_prefix_cap`!
        let mut witness_tried_so_far: Vec<CanonicalTerm<GlobalId>> = Vec::new();
        if let Some((w_ty, body_sc)) = open_scoped_exists(goal) {
            if depth > 0
                && st.witness_attempts_rem > 0
                && witness_tried_so_far.len() < st.witness_prefix_cap
            {
                if let Some(p) = try_existential_intro(
                    st,
                    ctx,
                    goal,
                    &w_ty,
                    &body_sc,
                    depth,
                    rec_depth,
                    allow_refutation,
                    require_canon,
                    false,
                    &mut witness_tried_so_far,
                )? {
                    return Ok(Some(p));
                }
            }
        }
        Ok(None)
    }

    fn finish(self, st: &mut DriverState<'_>, deferred: &Deferred) -> Step {
        let Self {
            ctx,
            goal,
            depth,
            allow_refutation,
            require_canon,
            ..
        } = self;
        // 12. Optional `NotionRegistry` leaf assist (ONLY when explicitly passed by caller via
        //     `obvious_prove_with_notions` — NEVER present for `Implicit`/`\obv`/`by definition`!).
        if let Some(reg) = st.notions {
            if st.notion_calls_rem > 0 {
                if let Some(auto_buf) = st.auto_imports.as_deref_mut() {
                    st.notion_calls_rem -= 1;
                    let saved = auto_buf.len();
                    let pool_before = st.pool.amount();
                    let notion_hit = prove_by_notion_auto_import_budgeted_with_pool(
                        ctx.global_typing(),
                        reg,
                        ctx,
                        auto_buf,
                        goal,
                        6,
                        2_048,
                        &mut st.pool,
                    );
                    st.stats.conversion_work_consumed = st
                        .stats
                        .conversion_work_consumed
                        .saturating_add(pool_before.saturating_sub(st.pool.amount()));
                    if let Some(np) = notion_hit {
                        if !require_canon {
                            return Ok(Some(np));
                        }
                        if st.proof_satisfies_requirement(ctx, &np, true) {
                            return Ok(Some(np));
                        }
                        st.saw_non_canonical_proof = true;
                        st.truncate_auto(saved);
                    } else {
                        st.truncate_auto(saved);
                    }
                }
            }
        }

        // 13. Deferred cooperative refutation fallback: run with remaining refutation budget when
        //     Step 5 either deferred zero-relevance (`sc == 0`) definition views (and Step 10b did not
        //     already unfold new hypotheses) or hit its initial cooperative slice before Steps 6-12.
        if allow_refutation
            && ((deferred.skipped_irrelevant_refut && !deferred.fallback_hypothesis_unfolded)
                || deferred.refut_hit_slice)
            && st.refutation_work > 0
        {
            let (refut_pf, _) = run_cooperative_refutation(
                st,
                ctx,
                goal,
                require_canon,
                deferred.skipped_irrelevant_refut && !deferred.fallback_hypothesis_unfolded,
                depth > 0,
            )?;
            if let Some(p) = refut_pf {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }
}

/// Iterative stack-safe conjunction proving (handles arbitrarily nested `A1 ∧ A2 ∧ ... ∧ An`).
#[allow(clippy::too_many_arguments)]
fn prove_conjunction_iterative(
    st: &mut DriverState<'_>,
    ctx: &ProofContext<GlobalId>,
    goal: &ScopedCheckedCore<GlobalId>,
    depth: usize,
    rec_depth: usize,
    allow_refutation: bool,
    require_canon: bool,
) -> Result<Option<BuiltProof<GlobalId>>, ObviousError> {
    enum Work {
        Prove(ScopedCheckedCore<GlobalId>, Option<usize>),
        Join(Option<usize>),
    }
    let saved = st.auto_len();
    // `goal` stays borrowed alive across the entire traversal, pinning every child `Arc::as_ptr`
    // in the conjunction DAG (never take `ScopedCheckedCore::term() as *const _`, which is by-value!).
    let mut stack = vec![Work::Prove(goal.clone(), None)];
    let mut proofs: Vec<BuiltProof<GlobalId>> = Vec::new();
    // Memoize repeated shared diamond-DAG conjunct subtrees (`R15-G3-P2-7`).
    let mut memo: Option<HashMap<usize, BuiltProof<GlobalId>>> = None;
    let mut steps = 0usize;
    let mut any_canon = false;
    while let Some(item) = stack.pop() {
        st.charge_focused()?;
        steps += 1;
        match item {
            Work::Prove(cur, arc_ptr) => {
                if let Some(ptr) = arc_ptr {
                    if let Some(cached) = memo.as_ref().and_then(|m| m.get(&ptr)) {
                        proofs.push(cached.clone());
                        continue;
                    }
                }
                if let CanonicalTerm::And(la, ra) = cur.term() {
                    let l_ptr = std::sync::Arc::as_ptr(la) as usize;
                    let r_ptr = std::sync::Arc::as_ptr(ra) as usize;
                    let Some((l, r)) = split_scoped_conjunction(&cur) else {
                        st.truncate_auto(saved);
                        return Ok(None);
                    };
                    stack.push(Work::Join(arc_ptr));
                    stack.push(Work::Prove(r, Some(r_ptr)));
                    stack.push(Work::Prove(l, Some(l_ptr)));
                } else {
                    let Some(p) = prove_focused(
                        st,
                        ctx,
                        &cur,
                        depth,
                        rec_depth + 1,
                        allow_refutation,
                        false,
                    )?
                    else {
                        st.truncate_auto(saved);
                        return Ok(None);
                    };
                    if require_canon && !any_canon && st.proof_satisfies_requirement(ctx, &p, true)
                    {
                        any_canon = true;
                    }
                    if steps > 8 {
                        if let Some(ptr) = arc_ptr {
                            memo.get_or_insert_with(HashMap::new).insert(ptr, p.clone());
                        }
                    }
                    proofs.push(p);
                }
            }
            Work::Join(arc_ptr) => {
                let pr = proofs.pop().ok_or(ObviousError::IntegrityFailure)?;
                let pl = proofs.pop().ok_or(ObviousError::IntegrityFailure)?;
                let joined = conjunction_introduction_proof(pl, pr)
                    .map_err(|_| ObviousError::IntegrityFailure)?;
                if steps > 8 {
                    if let Some(ptr) = arc_ptr {
                        memo.get_or_insert_with(HashMap::new)
                            .insert(ptr, joined.clone());
                    }
                }
                proofs.push(joined);
            }
        }
    }
    let Some(res) = proofs.pop() else {
        st.truncate_auto(saved);
        return Ok(None);
    };
    if require_canon && !any_canon {
        st.saw_non_canonical_proof = true;
        st.truncate_auto(saved);
        return Ok(None);
    }
    Ok(Some(res))
}
