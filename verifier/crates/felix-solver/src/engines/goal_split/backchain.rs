//! Goal-directed top-level implication backchaining (`ANT => CONCL`).
//!
//! When a closed premise `P = ANT => CONCL` has a structurally decomposable antecedent
//! (e.g. an instantiated first-order induction principle `Base ∧ Step => Goal` or
//! disjunctive case-split `∀x. (x = 0 ∨ ∃x'. x = s(x') ∧ IH) => P(x)`) and `CONCL`
//! alone directly entails the current goal (verified in pure logic via `direct`/`prop_inst`
//! with empty premises), reducing `ctx ⊢ goal` to `ctx ⊢ ANT` allows `goal_split` to
//! decompose `ANT` into clean independent subgoals instead of cross-multiplying `¬ANT ∨ CONCL`
//! during clausification.

use super::*;

#[derive(Clone, PartialEq, Eq)]
enum UltimateHead<G> {
    Global(G),
    /// Set equality with optional top-level global heads on LHS and RHS (`None` = wildcard).
    EqSet(Option<G>, Option<G>),
    EqOther(CoreType),
    And(Box<UltimateHead<G>>, Box<UltimateHead<G>>),
    Other,
}

fn top_global_head<G: Clone>(term: &CanonicalTerm<G>) -> Option<G> {
    match term.application_spine().0 {
        CanonicalTerm::Global(g) => Some(g.clone()),
        _ => None,
    }
}

impl<G: PartialEq> UltimateHead<G> {
    /// Returns `0` when incompatible, or a positive specificity score (`2..=4`) so exact
    /// LHS/RHS equality-head matches outrank generic wildcard equalities (`x = y`).
    fn match_quality(&self, goal_head: &Self) -> u8 {
        match (self, goal_head) {
            (_, Self::Other) | (Self::Other, _) => 0,
            (Self::Global(a), Self::Global(b)) => u8::from(a == b) * 4,
            (Self::EqOther(a), Self::EqOther(b)) => u8::from(a == b) * 3,
            (Self::EqSet(l1, r1), Self::EqSet(l2, r2)) => {
                let side = |a: &Option<G>, b: &Option<G>| match (a, b) {
                    (Some(x), Some(y)) => (x == y).then_some(2u8),
                    _ => Some(1u8),
                };
                let direct = side(l1, l2)
                    .zip(side(r1, r2))
                    .map(|(a, b)| a + b)
                    .unwrap_or(0);
                let swapped = side(l1, r2)
                    .zip(side(r1, l2))
                    .map(|(a, b)| a + b)
                    .unwrap_or(0);
                direct.max(swapped)
            }
            (Self::And(l1, r1), Self::And(l2, r2)) => {
                let q1 = l1.match_quality(l2).min(r1.match_quality(r2));
                let q2 = l1.match_quality(r2).min(r1.match_quality(l2));
                q1.max(q2)
                    .max(l1.match_quality(goal_head))
                    .max(r1.match_quality(goal_head))
            }
            (Self::And(l, r), _) => l.match_quality(goal_head).max(r.match_quality(goal_head)),
            (_, Self::And(gl, gr)) => {
                let ql = self.match_quality(gl);
                let qr = self.match_quality(gr);
                if ql > 0 && qr > 0 {
                    ql.min(qr)
                } else {
                    0
                }
            }
            _ => 0,
        }
    }
}

fn ultimate_head<G: Clone + PartialEq>(term: &CanonicalTerm<G>) -> UltimateHead<G> {
    ultimate_head_depth(term, 0)
}

fn ultimate_head_depth<G: Clone + PartialEq>(
    mut term: &CanonicalTerm<G>,
    and_depth: usize,
) -> UltimateHead<G> {
    let mut steps = 0usize;
    while steps < 24 {
        steps += 1;
        if and_depth < 4 {
            if let Some((_, a, b)) = extract_conj(term) {
                let ha = ultimate_head_depth(a, and_depth + 1);
                let hb = ultimate_head_depth(b, and_depth + 1);
                return match (ha, hb) {
                    (UltimateHead::Other, other) | (other, UltimateHead::Other) => other,
                    (l, r) => UltimateHead::And(Box::new(l), Box::new(r)),
                };
            }
        }
        match term {
            CanonicalTerm::Forall(_, b) | CanonicalTerm::Imp(_, b) => term = b.as_ref(),
            CanonicalTerm::App(_, _) => {
                return match term.application_spine().0 {
                    CanonicalTerm::Global(g) => UltimateHead::Global(g.clone()),
                    _ => UltimateHead::Other,
                };
            }
            CanonicalTerm::Global(g) => return UltimateHead::Global(g.clone()),
            CanonicalTerm::Eq(CoreType::Set, l, r) => {
                return UltimateHead::EqSet(top_global_head(l), top_global_head(r));
            }
            CanonicalTerm::Eq(ty, _, _) => return UltimateHead::EqOther(ty.clone()),
            _ => return UltimateHead::Other,
        }
    }
    UltimateHead::Other
}

fn ant_has_forall<G: Clone>(ant: &CanonicalTerm<G>) -> bool {
    let mut stack = vec![(ant, 0usize)];
    let mut visited = 0usize;
    while let Some((node, d)) = stack.pop() {
        visited += 1;
        if visited > 32 || d > 8 {
            continue;
        }
        if matches!(node, CanonicalTerm::Forall(_, _)) {
            return true;
        }
        if let Some((_, a, b)) = extract_conj(node) {
            stack.push((b, d + 1));
            stack.push((a, d + 1));
            continue;
        }
        if let CanonicalTerm::Or(a, b) | CanonicalTerm::Imp(a, b) = node {
            stack.push((b, d + 1));
            stack.push((a, d + 1));
        }
    }
    false
}

fn has_decomposable_antecedent<G: Clone>(ant: &CanonicalTerm<G>) -> bool {
    let mut cur = ant;
    for _ in 0..8 {
        match cur {
            CanonicalTerm::And(_, _) | CanonicalTerm::Or(_, _) => return true,
            CanonicalTerm::Forall(_, b) => cur = b.as_ref(),
            CanonicalTerm::Imp(a, b) => {
                if matches!(a.as_ref(), CanonicalTerm::Or(_, _) | CanonicalTerm::Exists(_, _))
                    || extract_conj(a).is_some()
                    || extract_disj_hyp(a).is_some()
                {
                    return true;
                }
                cur = b.as_ref();
            }
            _ => return extract_conj(cur).is_some() || extract_disj_hyp(cur).is_some(),
        }
    }
    false
}

enum BackchainKind<G> {
    /// Single decomposable antecedent `ANT => CONCL` (e.g. `(Base ∧ Step) => Concl`).
    Single {
        ant: CanonicalTerm<G>,
        concl: CanonicalTerm<G>,
    },
    /// Curried 2-antecedent induction `Base => (Step => CONCL)`, optionally prefixed by
    /// `∀x:Set. G_1(x) => ... => G_k(x) =>` instantiated at `inst_arg` with exact guard facts.
    Curried {
        inst_arg: Option<CanonicalTerm<G>>,
        guard_facts: Vec<ExtSource>,
        base: CanonicalTerm<G>,
        step: CanonicalTerm<G>,
        concl: CanonicalTerm<G>,
    },
}

struct BackchainCand<G> {
    source: ExtSource,
    kind: BackchainKind<G>,
}

/// Look up an exact fact matching `target` (living in `ctx`) among `ctx.hypotheses()` or
/// closed `FrozenCheckedCore` `premises` (capped at 512 and metered via `budget.prepay`).
fn find_exact_fact<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[crate::SolverPremise<'_, G>],
    target: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Option<ExtSource> {
    for (h_ix, h) in ctx.hypotheses().iter().enumerate() {
        if !budget.prepay(1, credit) {
            return None;
        }
        if h.term() == target {
            return Some(ExtSource::Hyp(h_ix));
        }
    }
    for (p_ix, p) in premises.iter().enumerate().take(512) {
        if !budget.prepay(1, credit) {
            return None;
        }
        if p.fact.term() == target {
            return Some(ExtSource::Premise(p_ix));
        }
    }
    None
}

fn concl_forall_count<G>(mut term: &CanonicalTerm<G>) -> usize {
    let mut n = 0usize;
    while let CanonicalTerm::Forall(_, b) = term {
        n += 1;
        if n >= 8 {
            break;
        }
        term = b.as_ref();
    }
    n
}

/// Extract curried induction candidates (`(∀x:Set.)? G_1 => ... => G_k => Base => Step => Concl`,
/// `0 <= k <= 2`) from `term` (already living in `ctx`), matching any leading atomic guards
/// against `ctx.hypotheses()` and closed `premises` under strict metering.
#[allow(clippy::too_many_arguments)]
fn extract_curried_inductions<G: Clone + Ord>(
    source: ExtSource,
    term: &CanonicalTerm<G>,
    ctx: &ProofContext<G>,
    premises: &[crate::SolverPremise<'_, G>],
    goal_head: &UltimateHead<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
    out: &mut Vec<(u8, bool, bool, usize, usize, BackchainCand<G>)>,
) {
    let is_hyp = matches!(source, ExtSource::Hyp(_));
    let ord_ix = match source {
        // Hypotheses are LIFO (oldest = highest index), so invert to preserve `ho_reduce` priority!
        ExtSource::Hyp(i) => usize::MAX - i,
        ExtSource::Premise(i) => i,
    };
    let (has_set_binder, body) = match term {
        CanonicalTerm::Forall(CoreType::Set, b) => (true, b.as_ref()),
        CanonicalTerm::Imp(_, _) => (false, term),
        _ => return,
    };
    // Collect top-level `Imp` chain: `a_0 => a_1 => ... => a_{m-1} => concl`.
    let mut imps: Vec<&CanonicalTerm<G>> = Vec::new();
    let mut cur = body;
    while let CanonicalTerm::Imp(a, b) = cur {
        if imps.len() >= 5 {
            return;
        }
        imps.push(a.as_ref());
        cur = b.as_ref();
    }
    if imps.len() < 2 {
        return;
    }
    // Split into `[leading_guards (0..=2), base, step]` -> `concl = cur`.
    let n = imps.len();
    let base_pat = imps[n - 2];
    let step_pat = imps[n - 1];
    let guard_pats = &imps[..n - 2];
    if guard_pats.len() > 2 || !ant_has_forall(step_pat) {
        return;
    }
    if !has_set_binder {
        let quality = ultimate_head(cur).match_quality(goal_head);
        if quality == 0 {
            return;
        }
        let mut guard_facts = Vec::with_capacity(guard_pats.len());
        for &gp in guard_pats {
            let Some(src) = find_exact_fact(ctx, premises, gp, budget, credit) else {
                return;
            };
            guard_facts.push(src);
        }
        out.push((
            quality,
            is_hyp,
            true,
            concl_forall_count(cur),
            ord_ix,
            BackchainCand {
                source,
                kind: BackchainKind::Curried {
                    inst_arg: None,
                    guard_facts,
                    base: base_pat.clone(),
                    step: step_pat.clone(),
                    concl: cur.clone(),
                },
            },
        ));
        return;
    }

    // Quantified guarded curried induction: `∀x:Set. G_1(x) => ... => G_k(x) => Base => Step => Concl`
    // (e.g. Isabelle `Finite_Set.finite_induct` instantiated with a predicate `P`).
    if guard_pats.is_empty() || premises.len() > 512 {
        return;
    }
    let quality = ultimate_head(cur).match_quality(goal_head);
    if quality == 0 {
        return;
    }
    // Match the last (most specific, non-sort) guard pattern first to harvest candidate witnesses `x`.
    let pivot_guard = *guard_pats.last().unwrap();
    let mut witnesses: Vec<CanonicalTerm<G>> = Vec::new();
    let mut try_harvest = |fact: &CanonicalTerm<G>, b: &mut BudgetTracker, cr: &mut usize| -> bool {
        if witnesses.len() >= 4 || !b.prepay(1, cr) {
            return false;
        }
        if !matches!(fact, CanonicalTerm::App(_, _)) {
            return true;
        }
        let mut bindings = vec![None; 1];
        if match_pred_def_pattern(pivot_guard, fact, 1, &mut bindings) {
            if let Some(w) = bindings.pop().flatten() {
                if ctx
                    .scoped_term(&w)
                    .ok()
                    .is_some_and(|sc| *sc.core_type() == CoreType::Set)
                    && !witnesses.contains(&w)
                {
                    witnesses.push(w);
                }
            }
        }
        witnesses.len() < 4
    };
    for h in ctx.hypotheses().iter().take(64) {
        if !try_harvest(h.term(), budget, credit) {
            break;
        }
    }
    for p in premises {
        if !try_harvest(p.fact.term(), budget, credit) {
            break;
        }
    }
    for w in witnesses {
        let mut guard_facts = Vec::with_capacity(guard_pats.len());
        let mut all_ok = true;
        for &gp in guard_pats {
            let inst_g = felix_core::instantiate_canonical(&w, gp);
            if let Some(src) = find_exact_fact(ctx, premises, &inst_g, budget, credit) {
                guard_facts.push(src);
            } else {
                all_ok = false;
                break;
            }
        }
        if !all_ok {
            continue;
        }
        let base = felix_core::instantiate_canonical(&w, base_pat);
        let step = felix_core::instantiate_canonical(&w, step_pat);
        let concl = felix_core::instantiate_canonical(&w, cur);
        if concl == base || concl == step {
            continue;
        }
        out.push((
            quality,
            is_hyp,
            true,
            concl_forall_count(&concl),
            ord_ix,
            BackchainCand {
                source,
                kind: BackchainKind::Curried {
                    inst_arg: Some(w),
                    guard_facts,
                    base,
                    step,
                    concl,
                },
            },
        ));
    }
}

/// Metered scan for closed premises or local derived hypotheses of shape `ANT => CONCL`
/// or `(∀x:Set. G_1 => ... =>) Base => Step => CONCL` whose conclusion matches `goal`.
fn find_backchain_candidates<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    premises: &[crate::SolverPremise<'_, G>],
    include_premises: bool,
    require_inductive_local: bool,
    budget: &mut BudgetTracker,
) -> Vec<BackchainCand<G>> {
    let goal_head = ultimate_head(goal);
    if goal_head == UltimateHead::Other {
        return Vec::new();
    }
    let mut credit = 0usize;
    let mut scored: Vec<(u8, bool, bool, usize, usize, BackchainCand<G>)> = Vec::new();
    // 1. Scan local hypotheses (e.g. HO induction axioms instantiated by `ho_reduce`).
    for (h_ix, h) in ctx.hypotheses().iter().take(64).enumerate() {
        if !budget.prepay(1, &mut credit) {
            break;
        }
        let ht = h.term();
        if let CanonicalTerm::Imp(ant, concl) = ht {
            if has_decomposable_antecedent(ant) {
                let has_fa = ant_has_forall(ant);
                if !require_inductive_local || has_fa {
                    let quality = ultimate_head(concl).match_quality(&goal_head);
                    if quality > 0 {
                        scored.push((
                            quality,
                            true,
                            has_fa,
                            concl_forall_count(concl),
                            usize::MAX - h_ix,
                            BackchainCand {
                                source: ExtSource::Hyp(h_ix),
                                kind: BackchainKind::Single {
                                    ant: ant.as_ref().clone(),
                                    concl: concl.as_ref().clone(),
                                },
                            },
                        ));
                    }
                }
            }
        }
        extract_curried_inductions(
            ExtSource::Hyp(h_ix),
            ht,
            ctx,
            premises,
            &goal_head,
            budget,
            &mut credit,
            &mut scored,
        );
    }
    // 2. Scan closed `FrozenCheckedCore` premises (`<= 512`; already closed, no shifting needed).
    if include_premises && premises.len() <= 512 {
        let n_binders = ctx.types().len();
        for (p_ix, prem) in premises.iter().enumerate() {
            if !budget.prepay(1, &mut credit) {
                break;
            }
            let pt = prem.fact.term();
            if let CanonicalTerm::Imp(ant, concl) = pt {
                if has_decomposable_antecedent(ant) {
                    let quality = ultimate_head(concl).match_quality(&goal_head);
                    if quality > 0 {
                        scored.push((
                            quality,
                            false,
                            ant_has_forall(ant),
                            concl_forall_count(concl),
                            p_ix,
                            BackchainCand {
                                source: ExtSource::Premise(p_ix),
                                kind: BackchainKind::Single {
                                    ant: ant.as_ref().clone(),
                                    concl: concl.as_ref().clone(),
                                },
                            },
                        ));
                    }
                }
            }
            if n_binders == 0 {
                extract_curried_inductions(
                    ExtSource::Premise(p_ix),
                    pt,
                    ctx,
                    premises,
                    &goal_head,
                    budget,
                    &mut credit,
                    &mut scored,
                );
            }
        }
    }
    scored.sort_by_key(|&(q, is_hyp, has_fa, c_fa, ix, _)| {
        (
            std::cmp::Reverse(q),
            std::cmp::Reverse(is_hyp),
            std::cmp::Reverse(has_fa),
            std::cmp::Reverse(c_fa),
            ix,
        )
    });
    scored.into_iter().take(6).map(|(_, _, _, _, _, c)| c).collect()
}

/// Fast O(premises) check used by `goal_split::should_attempt_inner`.
pub(super) fn find_backchain_imp_premises<G: Clone + Ord>(
    goal: &CanonicalTerm<G>,
    premises: &[crate::SolverPremise<'_, G>],
) -> Vec<usize> {
    if premises.len() > 512 {
        return Vec::new();
    }
    let goal_head = ultimate_head(goal);
    if goal_head == UltimateHead::Other {
        return Vec::new();
    }
    let mut scored: Vec<(u8, bool, usize)> = Vec::new();
    for (ix, prem) in premises.iter().enumerate() {
        let CanonicalTerm::Imp(ant, concl) = prem.fact.term() else {
            continue;
        };
        if !has_decomposable_antecedent(ant) {
            continue;
        }
        let quality = ultimate_head(concl).match_quality(&goal_head);
        if quality > 0 {
            scored.push((quality, ant_has_forall(ant), ix));
        }
    }
    scored.sort_by_key(|&(q, has_fa, ix)| (std::cmp::Reverse(q), std::cmp::Reverse(has_fa), ix));
    scored.into_iter().take(4).map(|(_, _, ix)| ix).collect()
}

/// Fast metered check for `ho_reduce::finish`: does `ctx` hold a derived induction
/// hypothesis (requiring a `Forall`-quantified step) whose conclusion matches `goal`'s head?
pub(super) fn has_local_backchain_candidate<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    premises: &[crate::SolverPremise<'_, G>],
    budget: &mut BudgetTracker,
) -> bool {
    !find_backchain_candidates(ctx, goal, premises, false, true, budget).is_empty()
}

/// Fast metered zero-search ND check: prove `ext_ctx (= ctx, concl) ⊢ goal` when `concl` is a
/// guarded universal `∀x_1..x_m:Set. G_1 => ... => G_k => tail` (`0 <= m <= 3`, `0 <= k <= 3`)
/// whose `tail` (predicate or symmetric `Set` equality) matches `goal` and whose instantiated
/// guards match exact hypotheses in `ctx` or closed premises in `root_premises`.
fn try_direct_guarded_concl_entails<G: Clone + Ord>(
    ext_ctx: &ProofContext<G>,
    ctx: &ProofContext<G>,
    concl: &CanonicalTerm<G>,
    goal: &CanonicalTerm<G>,
    root_premises: &[crate::SolverPremise<'_, G>],
    budget: &mut BudgetTracker,
    sub_rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    enum Step {
        Forall,
        Imp,
    }
    let mut steps: Vec<Step> = Vec::new();
    let mut m = 0usize;
    let mut cur = concl;
    for _ in 0..8 {
        match cur {
            CanonicalTerm::Forall(CoreType::Set, b) if m < 3 => {
                steps.push(Step::Forall);
                m += 1;
                cur = b.as_ref();
            }
            CanonicalTerm::Imp(_, b) if steps.len() < 6 => {
                steps.push(Step::Imp);
                cur = b.as_ref();
            }
            _ => break,
        }
    }
    if steps.is_empty() {
        return None;
    }
    let mut bindings = vec![None; m];
    let mut symm_eq = false;
    let matched = if m == 0 {
        if cur == goal {
            true
        } else if let (
            CanonicalTerm::Eq(CoreType::Set, pl, pr),
            CanonicalTerm::Eq(CoreType::Set, gl, gr),
        ) = (cur, goal)
        {
            if pl == gr && pr == gl {
                symm_eq = true;
                true
            } else {
                false
            }
        } else {
            false
        }
    } else if match_pred_def_pattern(cur, goal, m, &mut bindings) {
        true
    } else if let (
        CanonicalTerm::Eq(CoreType::Set, pl, pr),
        CanonicalTerm::Eq(CoreType::Set, gl, gr),
    ) = (cur, goal)
    {
        let mut b_dir = vec![None; m];
        if match_pred_def_pattern(pl, gl, m, &mut b_dir)
            && match_pred_def_pattern(pr, gr, m, &mut b_dir)
        {
            bindings = b_dir;
            true
        } else {
            let mut b_swap = vec![None; m];
            if match_pred_def_pattern(pl, gr, m, &mut b_swap)
                && match_pred_def_pattern(pr, gl, m, &mut b_swap)
            {
                bindings = b_swap;
                symm_eq = true;
                true
            } else {
                false
            }
        }
    } else {
        false
    };
    if !matched || bindings.iter().any(Option::is_none) {
        return None;
    }
    let args: Vec<CanonicalTerm<G>> = bindings.into_iter().map(Option::unwrap).collect();
    for a in &args {
        if !ctx
            .scoped_term(a)
            .ok()
            .is_some_and(|sc| *sc.core_type() == CoreType::Set)
        {
            return None;
        }
    }
    let mut credit = 0usize;
    let cp = sub_rec.checkpoint();
    let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
        let mut pf = sub_rec.use_hypothesis_in(ext_ctx, 0)?;
        let mut arg_i = 0usize;
        for step in steps {
            match step {
                Step::Forall => {
                    let a_sc = ext_ctx
                        .scoped_term(&args[arg_i])
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    pf = sub_rec.prove_forall_elim(pf, a_sc)?;
                    arg_i += 1;
                }
                Step::Imp => {
                    let inst_g = match pf.statement().term() {
                        CanonicalTerm::Imp(g, _) => g.as_ref().clone(),
                        _ => return Err(ReconstructError::CoreCheck),
                    };
                    let src = find_exact_fact(ctx, root_premises, &inst_g, budget, &mut credit)
                        .ok_or(ReconstructError::CoreCheck)?;
                    let g_pf = match src {
                        ExtSource::Hyp(h_ix) => sub_rec.use_hypothesis_in(ext_ctx, h_ix + 1)?,
                        ExtSource::Premise(p_ix) => sub_rec.use_premise_in(ext_ctx, p_ix)?,
                    };
                    pf = sub_rec.prove_imp_elim(pf, g_pf)?;
                }
            }
        }
        if symm_eq {
            pf = sub_rec.prove_symm_in(ext_ctx, pf)?;
        }
        Ok(pf)
    })();
    match res {
        Ok(pf) if pf.statement().term() == goal => Some(pf),
        _ => {
            sub_rec.rollback(cp);
            None
        }
    }
}

/// Prove `ctx, concl ⊢ goal` via direct guarded ND matching or pure logic (zero external
/// premises) inside a tiny work cap while strictly respecting `backchain_floor`.
#[allow(clippy::too_many_arguments)]
fn prove_concl_entails_goal<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    concl_sc: &ScopedCheckedCore<G>,
    goal: &ScopedCheckedCore<G>,
    root_problem: &SolverProblem<'_, G>,
    backchain_floor: usize,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> Result<(Option<BuiltProof<G>>, usize), IncompleteReason> {
    let ext_ctx = ctx.extend_hypothesis(concl_sc.clone());
    let Ok(ext_goal) = ext_ctx.scoped_term(goal.term()) else {
        return Ok((None, 0));
    };
    {
        let avail = budget.remaining_work().saturating_sub(backchain_floor);
        if avail >= 16 {
            let mut sub_rec = reconstructor.with_context(&ext_ctx);
            let cap = avail.min(256);
            let mut slice = budget.with_work_cap(cap);
            let direct_pf = try_direct_guarded_concl_entails(
                &ext_ctx,
                ctx,
                concl_sc.term(),
                goal.term(),
                root_problem.premises,
                &mut slice,
                &mut sub_rec,
            );
            budget.settle(cap, &slice);
            if let Some(rej) = sub_rec.rejection() {
                return Err(rej);
            }
            if let Some(pf) = direct_pf {
                reconstructor.commit_context_child(sub_rec);
                return Ok((Some(pf), 0));
            }
        }
    }
    let sub = SolverProblem {
        ctx: &ext_ctx,
        goal: &ext_goal,
        premises: &[],
        task_mode: crate::SolverTaskMode::Theorem,
        import_base: root_problem.import_base,
    };
    let mut clauses = 0usize;
    for (run_fn, cap, force_t1) in [
        (
            crate::engines::direct::run
                as fn(
                    &SolverProblem<'_, G>,
                    &mut BudgetTracker,
                    &mut ProofReconstructor<'_, G>,
                ) -> EngineResult<G>,
            64usize,
            false,
        ),
        (crate::engines::prop_inst::run, 256usize, false),
        (crate::engines::superposition::run, 1024usize, true),
    ] {
        let avail = budget.remaining_work().saturating_sub(backchain_floor);
        if avail < 16 {
            return Ok((None, clauses));
        }
        let eff = cap.min(avail);
        let mut sub_rec = reconstructor.with_context(&ext_ctx);
        let outcome = if force_t1 {
            budget.run_tier1_capped(eff, |b| run_fn(&sub, b, &mut sub_rec))
        } else {
            budget.run_capped(eff, |b| run_fn(&sub, b, &mut sub_rec))
        };
        match outcome {
            EngineResult::Proved {
                proof,
                clauses_generated,
                ..
            } => {
                clauses = clauses.saturating_add(clauses_generated);
                if let Some(rej) = sub_rec.rejection() {
                    return Err(rej);
                }
                if proof.statement().term() == goal.term() {
                    reconstructor.commit_context_child(sub_rec);
                    return Ok((Some(proof), clauses));
                }
            }
            EngineResult::Incomplete {
                reason,
                clauses_generated,
                ..
            } => {
                clauses = clauses.saturating_add(clauses_generated);
                if let Some(rej) = sub_rec.rejection() {
                    return Err(rej);
                }
                if reason.is_rejected() {
                    return Err(reason);
                }
            }
        }
    }
    Ok((None, clauses))
}

/// Attempt top-level implication backchaining in Tier-2/3 (both premises and derived
/// local induction hypotheses, supporting both `ANT => CONCL` and curried `Base => Step => CONCL`).
/// Returns `(Some(EngineResult), 0, 0)` on terminal success/rejection, or
/// `(None, miss_work, miss_clauses)` to fall through cleanly while accounting for all
/// spent work and generated clauses.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_backchain_imp<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &ScopedCheckedCore<G>,
    root_problem: &SolverProblem<'_, G>,
    depth: usize,
    inherited_unpacked_ex: &BTreeSet<usize>,
    inherited_unfolded: &BTreeSet<usize>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> (Option<EngineResult<G>>, usize, usize) {
    if !budget.is_tier2() || budget.remaining_work() < 2048 {
        return (None, 0, 0);
    }
    let before = budget.remaining_work();
    // Reserve >= 1/2 of `before` for normal `goal_split` + downstream engines, using
    // overflow-free `share(...)` so `max_work == usize::MAX` never panics or wraps.
    let backchain_floor = crate::engines::share(before, 1, 2);
    let scan_cap = before.saturating_sub(backchain_floor).min(512);
    let cands = {
        let mut scan_slice = budget.with_work_cap(scan_cap);
        let found = find_backchain_candidates(
            ctx,
            goal.term(),
            root_problem.premises,
            true,
            false,
            &mut scan_slice,
        );
        budget.settle(scan_cap, &scan_slice);
        found
    };
    if cands.is_empty() {
        return (None, before - budget.remaining_work(), 0);
    }
    let per_try_cap = crate::engines::share(before, 1, 3);
    let mut total_clauses = 0usize;
    let mut tried_ant = 0usize;
    let cands_len = cands.len();
    for (cand_pos, cand) in cands.into_iter().enumerate() {
        let avail = budget.remaining_work().saturating_sub(backchain_floor);
        if tried_ant >= 2 || avail < 512 {
            break;
        }
        let concl_term = match &cand.kind {
            BackchainKind::Single { concl, .. } | BackchainKind::Curried { concl, .. } => concl,
        };
        let Ok(concl_sc) = ctx.scoped_term(concl_term) else {
            continue;
        };
        let mut trial_rec = reconstructor.clone();
        let pf_concl_to_goal = match prove_concl_entails_goal(
            ctx,
            &concl_sc,
            goal,
            root_problem,
            backchain_floor,
            budget,
            &mut trial_rec,
        ) {
            Ok((Some(pf), c)) => {
                total_clauses = total_clauses.saturating_add(c);
                pf
            }
            Ok((None, c)) => {
                total_clauses = total_clauses.saturating_add(c);
                continue;
            }
            Err(rej) => {
                return (
                    Some(EngineResult::Incomplete {
                        reason: rej,
                        work_used: before - budget.remaining_work(),
                        clauses_generated: total_clauses,
                    }),
                    0,
                    0,
                );
            }
        };
        tried_ant += 1;
        let sub_avail = budget.remaining_work().saturating_sub(backchain_floor);
        if sub_avail < 256 {
            break;
        }
        let is_last_try = tried_ant >= 2 || cand_pos + 1 == cands_len;
        let sub_cap = if is_last_try {
            sub_avail
        } else {
            per_try_cap.min(sub_avail)
        };
        let child_depth = depth + 1;
        let materialize_src = |rec: &mut ProofReconstructor<'_, G>, src: ExtSource| match src {
            ExtSource::Premise(p_ix) => rec.use_premise_in(ctx, p_ix),
            ExtSource::Hyp(h_ix) => rec.use_hypothesis_in(ctx, h_ix),
        };
        match cand.kind {
            BackchainKind::Single { ant, .. } => {
                let Ok(ant_sc) = ctx.scoped_term(&ant) else {
                    continue;
                };
                let outcome = budget.run_capped(sub_cap, |b| {
                    solve_decomposed(
                        ctx,
                        &ant_sc,
                        root_problem,
                        child_depth,
                        0,
                        inherited_unpacked_ex,
                        inherited_unfolded,
                        b,
                        &mut trial_rec,
                    )
                });
                match outcome {
                    EngineResult::Proved {
                        proof: pf_ant,
                        clauses_generated,
                        ..
                    } => {
                        total_clauses = total_clauses.saturating_add(clauses_generated);
                        let combined = (|| -> Result<BuiltProof<G>, ReconstructError> {
                            let pf_src = materialize_src(&mut trial_rec, cand.source)?;
                            let pf_concl = trial_rec.prove_imp_elim(pf_src, pf_ant)?;
                            let pf_imp = trial_rec.prove_imp_intro(concl_sc, pf_concl_to_goal)?;
                            trial_rec.prove_imp_elim(pf_imp, pf_concl)
                        })();
                        match combined {
                            Ok(full_pf) => {
                                *reconstructor = trial_rec;
                                return (
                                    Some(EngineResult::Proved {
                                        proof: full_pf,
                                        work_used: before - budget.remaining_work(),
                                        clauses_generated: total_clauses,
                                    }),
                                    0,
                                    0,
                                );
                            }
                            Err(err) if err.reason().is_rejected() => {
                                return (
                                    Some(EngineResult::Incomplete {
                                        reason: err.reason(),
                                        work_used: before - budget.remaining_work(),
                                        clauses_generated: total_clauses,
                                    }),
                                    0,
                                    0,
                                );
                            }
                            Err(_) => {}
                        }
                    }
                    EngineResult::Incomplete {
                        reason,
                        clauses_generated,
                        ..
                    } => {
                        total_clauses = total_clauses.saturating_add(clauses_generated);
                        if reason.is_rejected() {
                            return (
                                Some(EngineResult::Incomplete {
                                    reason,
                                    work_used: before - budget.remaining_work(),
                                    clauses_generated: total_clauses,
                                }),
                                0,
                                0,
                            );
                        }
                    }
                }
            }
            BackchainKind::Curried {
                inst_arg,
                guard_facts,
                base,
                step,
                ..
            } => {
                let (Ok(base_sc), Ok(step_sc)) = (ctx.scoped_term(&base), ctx.scoped_term(&step))
                else {
                    continue;
                };
                let curried_outcome = budget.run_capped(sub_cap, |cb| {
                    let base_cap = crate::engines::share(cb.remaining_work(), 2, 5).max(1);
                    match cb.run_capped(base_cap, |b1| {
                        solve_decomposed(
                            ctx,
                            &base_sc,
                            root_problem,
                            child_depth,
                            0,
                            inherited_unpacked_ex,
                            inherited_unfolded,
                            b1,
                            &mut trial_rec,
                        )
                    }) {
                        EngineResult::Proved {
                            proof: pf_base,
                            work_used: w1,
                            clauses_generated: c1,
                        } => match solve_decomposed(
                            ctx,
                            &step_sc,
                            root_problem,
                            child_depth,
                            0,
                            inherited_unpacked_ex,
                            inherited_unfolded,
                            cb,
                            &mut trial_rec,
                        ) {
                            EngineResult::Proved {
                                proof: pf_step,
                                work_used: w2,
                                clauses_generated: c2,
                            } => {
                                let combined = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                    let mut pf_ind = materialize_src(&mut trial_rec, cand.source)?;
                                    if let Some(arg) = inst_arg {
                                        let arg_sc = ctx
                                            .scoped_term(&arg)
                                            .map_err(|_| ReconstructError::CoreCheck)?;
                                        pf_ind = trial_rec.prove_forall_elim(pf_ind, arg_sc)?;
                                    }
                                    for g_src in guard_facts {
                                        let g_pf = materialize_src(&mut trial_rec, g_src)?;
                                        pf_ind = trial_rec.prove_imp_elim(pf_ind, g_pf)?;
                                    }
                                    let pf_step_to_concl =
                                        trial_rec.prove_imp_elim(pf_ind, pf_base)?;
                                    let pf_concl =
                                        trial_rec.prove_imp_elim(pf_step_to_concl, pf_step)?;
                                    let pf_imp =
                                        trial_rec.prove_imp_intro(concl_sc, pf_concl_to_goal)?;
                                    trial_rec.prove_imp_elim(pf_imp, pf_concl)
                                })();
                                match combined {
                                    Ok(full_pf) => EngineResult::Proved {
                                        proof: full_pf,
                                        work_used: w1.saturating_add(w2),
                                        clauses_generated: c1.saturating_add(c2),
                                    },
                                    Err(err) => EngineResult::Incomplete {
                                        reason: err.reason(),
                                        work_used: w1.saturating_add(w2),
                                        clauses_generated: c1.saturating_add(c2),
                                    },
                                }
                            }
                            incomplete => incomplete.with_prior(w1, c1),
                        },
                        incomplete => incomplete,
                    }
                });
                match curried_outcome {
                    EngineResult::Proved {
                        proof: full_pf,
                        clauses_generated,
                        ..
                    } => {
                        total_clauses = total_clauses.saturating_add(clauses_generated);
                        *reconstructor = trial_rec;
                        return (
                            Some(EngineResult::Proved {
                                proof: full_pf,
                                work_used: before - budget.remaining_work(),
                                clauses_generated: total_clauses,
                            }),
                            0,
                            0,
                        );
                    }
                    EngineResult::Incomplete {
                        reason,
                        clauses_generated,
                        ..
                    } => {
                        total_clauses = total_clauses.saturating_add(clauses_generated);
                        if reason.is_rejected() {
                            return (
                                Some(EngineResult::Incomplete {
                                    reason,
                                    work_used: before - budget.remaining_work(),
                                    clauses_generated: total_clauses,
                                }),
                                0,
                                0,
                            );
                        }
                    }
                }
            }
        }
    }
    (None, before - budget.remaining_work(), total_clauses)
}
