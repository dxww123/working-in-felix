//! 0-TCB backward goal-directed structural induction engine inside `ho_reduce`.
//!
//! Recognizes general 1-ary structural induction schemas across all common binder/guard
//! layouts (`Coq` curried `∀P. Base => Step => ∀n. g(n) => P @ n`, `HOL4` conjunctive
//! `∀P. (Base ∧ Step) => ∀n. g(n) => P @ n`, `Isabelle` `∀P. ∀n. g(n) => Base => Step => P @ n`,
//! and guarded set/strong induction `∀n. g(n) => ∀P. finite(n) => Base => Step => P @ n`),
//! synthesizes universally generalized and guarded induction predicates (supporting up to
//! 5 generalized ambient binders, repeated-subterm generalization, and optional neural
//! `SynthesisTask::InductionPred` suggestions when `guidance::synthesizes()`), proves Base
//! obligations fail-fast before Step obligations, supports 2-level nested induction via
//! `Depth::next_ind()`, and reconstructs every step strictly through `felix-kernel`.

use super::*;

const MAX_GEN_BINDERS: usize = 5;
const MAX_PARAM_BINDERS: usize = 6;
const MAX_SCHEMA_STEPS: usize = 24;
const MAX_SCHEMA_BRANCHES: usize = 6;
const MAX_COLLECTED_SCHEMAS: usize = 12;
const MAX_BINARY_SCHEMAS: usize = 4;
const MAX_PRED_SIZE: usize = 256;
const MAX_GUARD_SIZE: usize = 48;

#[derive(Clone)]
pub(in crate::engines) enum PrePostStep<G> {
    ForallParam {
        param_index: usize,
    },
    ParamGuard {
        guard_index: usize,
        template: CanonicalTerm<G>,
        depth_at_guard: usize,
    },
    ForallP,
    ForallTarget,
    TargetGuard {
        guard_index: usize,
        template: CanonicalTerm<G>,
        depth_at_guard: usize,
        p_slot: Option<usize>,
        x_slot: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::engines) enum LeafKind {
    PredGuard,
    Base,
    Step,
}

pub(in crate::engines) struct InductionSchema<G> {
    pub(in crate::engines) source: FactRef,
    pub(in crate::engines) param_tys: Vec<CoreType>,
    pub(in crate::engines) param_slots: Vec<usize>,
    pub(in crate::engines) p_slot: usize,
    pub(in crate::engines) num_param_guards: usize,
    pub(in crate::engines) pre_steps: Vec<PrePostStep<G>>,
    pub(in crate::engines) num_obligations: usize,
    pub(in crate::engines) post_steps: Vec<PrePostStep<G>>,
    /// For each obligation `0..num_obligations`, leaf-order `LeafKind` tags matching
    /// left-to-right `extract_conj` flattening (depth <= 4).
    pub(in crate::engines) obligation_leaf_kinds: Vec<Vec<LeafKind>>,
    pub(in crate::engines) has_pred_guard: bool,
    pub(in crate::engines) num_target_guards: usize,
    pub(in crate::engines) is_strong: bool,
    /// Constructor head symbols extracted from schema branches (e.g. `O`/`S`, `Nil`/`Cons`).
    pub(in crate::engines) ctor_heads: Vec<G>,
    /// Target-guard head symbols (e.g. `g_s0`) excluded from recursive-position scoring.
    pub(in crate::engines) guard_heads: Vec<G>,
}

#[derive(Clone)]
pub(in crate::engines) enum BinaryPrePostStep<G> {
    ForallParam {
        param_index: usize,
    },
    ParamGuard {
        guard_index: usize,
        template: CanonicalTerm<G>,
        depth_at_guard: usize,
    },
    ForallP,
    ForallTarget {
        target_index: usize,
    },
    TargetGuard {
        guard_index: usize,
        template: CanonicalTerm<G>,
        depth_at_guard: usize,
    },
}

pub(in crate::engines) struct BinaryRelIndSchema<G> {
    pub(in crate::engines) source: FactRef,
    pub(in crate::engines) param_tys: Vec<CoreType>,
    pub(in crate::engines) param_slots: Vec<usize>,
    pub(in crate::engines) x_slots: [usize; 2],
    pub(in crate::engines) p_slot: usize,
    pub(in crate::engines) num_param_guards: usize,
    pub(in crate::engines) pre_steps: Vec<BinaryPrePostStep<G>>,
    pub(in crate::engines) num_obligations: usize,
    pub(in crate::engines) post_steps: Vec<BinaryPrePostStep<G>>,
    pub(in crate::engines) obligation_leaf_kinds: Vec<Vec<LeafKind>>,
    pub(in crate::engines) num_target_guards: usize,
    pub(in crate::engines) is_strong: bool,
}

pub(super) enum CollectedSchema<G> {
    Unary(InductionSchema<G>),
    Binary(BinaryRelIndSchema<G>),
}

struct BinaryIndCandidate<G> {
    schema_idx: usize,
    param_vals: Vec<CanonicalTerm<G>>,
    param_guard_refs: Vec<FactRef>,
    targets: [CanonicalTerm<G>; 2],
    target_guard_refs: Vec<FactRef>,
    pred_lam: CanonicalTerm<G>,
    gen_terms: Vec<CanonicalTerm<G>>,
    hyp_guard_refs: Vec<FactRef>,
    priority: (u8, usize, usize),
}

struct PairExhaustionAxiom<G> {
    source: FactRef,
    ctor_head: G,
    y_guard: Option<CanonicalTerm<G>>,
    a_guard: Option<CanonicalTerm<G>>,
    b_guard: Option<CanonicalTerm<G>>,
    eq_flipped: bool,
}

struct IndCandidate<G> {
    schema_idx: usize,
    param_vals: Vec<CanonicalTerm<G>>,
    param_guard_refs: Vec<FactRef>,
    target: CanonicalTerm<G>,
    target_guard_refs: Vec<FactRef>,
    pred_lam: CanonicalTerm<G>,
    gen_terms: Vec<CanonicalTerm<G>>,
    hyp_guard_refs: Vec<FactRef>,
    /// Lower priority score is tried first.
    priority: (u8, usize, usize),
}

enum ConjTree<G> {
    Leaf {
        raw: CanonicalTerm<G>,
        norm: CanonicalTerm<G>,
        kind: LeafKind,
    },
    Branch {
        is_classical: bool,
        left: Box<ConjTree<G>>,
        right: Box<ConjTree<G>>,
    },
}

/// Parse a 1-ary structural, parameterized (e.g. `Sorted_ind` / `Acc_ind` / `ccpo.iterates.induct`
/// / polymorphic datatype induction with `0..=6` parameters in any binder order), or strong/well-founded
/// induction schema from `formula` living in `ctx`. Purely syntactic (zero hardcoded symbol names).
pub(in crate::engines) fn parse_induction_schema<G: Clone + Eq>(
    source: FactRef,
    formula: &CanonicalTerm<G>,
    set_to_prop: &CoreType,
) -> Option<InductionSchema<G>> {
    // Reject guarded HO extensionality congruence axioms upfront (`∀P Q. (∀x. P x <=> Q x) => ...`).
    if is_guarded_ho_cong_axiom(formula) {
        return None;
    }
    enum RawStep<'a, G> {
        Forall { slot: usize, ty: &'a CoreType },
        Imp { depth: usize, ant: &'a CanonicalTerm<G> },
    }
    let mut raw_steps: Vec<RawStep<'_, G>> = Vec::new();
    let mut binder_tys: Vec<&CoreType> = Vec::new();
    let mut cur = formula;
    let mut d = 0usize;

    for _ in 0..MAX_SCHEMA_STEPS {
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                raw_steps.push(RawStep::Forall { slot: d, ty });
                binder_tys.push(ty);
                d += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(ant, rest) => {
                raw_steps.push(RawStep::Imp {
                    depth: d,
                    ant: ant.as_ref(),
                });
                cur = rest.as_ref();
            }
            _ => break,
        }
    }

    if d < 2 || d > MAX_PARAM_BINDERS + 2 {
        return None;
    }
    let CanonicalTerm::App(concl_f, concl_a) = cur else {
        return None;
    };
    let (CanonicalTerm::Bound(p_end), CanonicalTerm::Bound(x_end)) =
        (concl_f.as_ref(), concl_a.as_ref())
    else {
        return None;
    };
    if *p_end >= d || *x_end >= d || p_end == x_end {
        return None;
    }
    let p_slot = d - 1 - *p_end;
    let x_slot = d - 1 - *x_end;
    if binder_tys[p_slot] != set_to_prop || *binder_tys[x_slot] != CoreType::Set {
        return None;
    }

    let mut param_tys: Vec<CoreType> = Vec::new();
    let mut param_slots: Vec<usize> = Vec::new();
    let mut num_param_guards = 0usize;
    let mut pre_steps: Vec<PrePostStep<G>> = Vec::new();
    let mut post_steps: Vec<PrePostStep<G>> = Vec::new();
    let mut raw_obligations: Vec<(&CanonicalTerm<G>, usize)> = Vec::new();
    let mut num_target_guards = 0usize;
    let mut seen_obligation = false;
    let mut in_post = false;

    for ev in raw_steps {
        match ev {
            RawStep::Forall { slot, ty } => {
                if slot == p_slot {
                    if seen_obligation {
                        return None;
                    }
                    pre_steps.push(PrePostStep::ForallP);
                } else if slot == x_slot {
                    if seen_obligation {
                        in_post = true;
                        post_steps.push(PrePostStep::ForallTarget);
                    } else {
                        pre_steps.push(PrePostStep::ForallTarget);
                    }
                } else {
                    if seen_obligation || param_tys.len() >= MAX_PARAM_BINDERS {
                        return None;
                    }
                    let pidx = param_tys.len();
                    param_tys.push(ty.clone());
                    param_slots.push(slot);
                    pre_steps.push(PrePostStep::ForallParam { param_index: pidx });
                }
            }
            RawStep::Imp { depth, ant } => {
                let p_idx = (p_slot < depth).then(|| depth - 1 - p_slot);
                let x_idx = (x_slot < depth).then(|| depth - 1 - x_slot);
                let mentions_p = p_idx.is_some_and(|pi| has_free_bound(ant, pi));
                if mentions_p {
                    if in_post || raw_obligations.len() >= 4 {
                        return None;
                    }
                    if x_idx.is_some_and(|xi| has_free_bound(ant, xi)) {
                        return None;
                    }
                    if term_size_bounded(ant, 513) > 512 {
                        return None;
                    }
                    seen_obligation = true;
                    raw_obligations.push((ant, p_idx?));
                } else if let Some(xi) = x_idx.filter(|&xi| has_free_bound(ant, xi)) {
                    let _ = xi;
                    if term_size_bounded(ant, MAX_GUARD_SIZE + 1) > MAX_GUARD_SIZE {
                        return None;
                    }
                    let step = PrePostStep::TargetGuard {
                        guard_index: num_target_guards,
                        template: ant.clone(),
                        depth_at_guard: depth,
                        p_slot: (p_slot < depth).then_some(p_slot),
                        x_slot,
                    };
                    num_target_guards += 1;
                    if seen_obligation {
                        in_post = true;
                        post_steps.push(step);
                    } else {
                        pre_steps.push(step);
                    }
                } else if !seen_obligation
                    && !param_slots.is_empty()
                    && num_param_guards < MAX_PARAM_BINDERS
                    && term_size_bounded(ant, MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE
                    && param_slots
                        .iter()
                        .any(|&ps| ps < depth && has_free_bound(ant, depth - 1 - ps))
                {
                    pre_steps.push(PrePostStep::ParamGuard {
                        guard_index: num_param_guards,
                        template: ant.clone(),
                        depth_at_guard: depth,
                    });
                    num_param_guards += 1;
                } else {
                    return None;
                }
            }
        }
    }

    if raw_obligations.is_empty() {
        return None;
    }

    // Validate all obligation leaves are genuine constructor/inductive branches (`>= 1` base +
    // `>= 1` recursive step, OR strong/well-founded induction step(s) with quantified IH such as
    // `∀x. (∀y. ... => P y) => P x` or `ccpo.iterates.induct`), allowing up to 2 predicate-
    // compatibility guard obligations (e.g. Coq `Proper(respectful(=, <=>), P)`).
    let mut obligation_leaf_kinds: Vec<Vec<LeafKind>> = Vec::with_capacity(raw_obligations.len());
    let mut ctor_heads: Vec<G> = Vec::new();
    let mut total_branches = 0usize;
    let mut pred_guard_count = 0usize;
    let mut base_count = 0usize;
    let mut step_count = 0usize;
    let mut strong_count = 0usize;

    for (ant, p_idx) in raw_obligations {
        let mut leaves: Vec<&CanonicalTerm<G>> = Vec::new();
        flatten_conj_refs(ant, 0, &mut leaves);
        let mut kinds = Vec::with_capacity(leaves.len());
        for leaf in leaves {
            let (kind, is_strong_wf, ctor_head) = classify_ind_branch(leaf, p_idx)?;
            if let Some(ch) = ctor_head {
                if !ctor_heads.contains(&ch) {
                    ctor_heads.push(ch);
                }
            }
            match kind {
                LeafKind::PredGuard => {
                    pred_guard_count += 1;
                    if pred_guard_count > 2 {
                        return None;
                    }
                }
                LeafKind::Base => {
                    total_branches += 1;
                    base_count += 1;
                }
                LeafKind::Step => {
                    total_branches += 1;
                    step_count += 1;
                    if is_strong_wf {
                        strong_count += 1;
                    }
                }
            }
            if total_branches > MAX_SCHEMA_BRANCHES {
                return None;
            }
            kinds.push(kind);
        }
        obligation_leaf_kinds.push(kinds);
    }

    let is_strong = strong_count >= 1 && base_count == 0;
    if !is_strong && (total_branches < 2 || base_count == 0 || step_count == 0) {
        return None;
    }

    // For parameterized schemas, ensure every parameter occurs in at least one
    // `ParamGuard` or `TargetGuard` so parameter bindings are deterministically inferable!
    if !param_tys.is_empty() {
        let mut covered = vec![false; param_tys.len()];
        for step in pre_steps.iter().chain(post_steps.iter()) {
            match step {
                PrePostStep::ParamGuard {
                    template,
                    depth_at_guard,
                    ..
                }
                | PrePostStep::TargetGuard {
                    template,
                    depth_at_guard,
                    ..
                } => {
                    for (pidx, &pslot) in param_slots.iter().enumerate() {
                        if pslot < *depth_at_guard
                            && has_free_bound(template, *depth_at_guard - 1 - pslot)
                        {
                            covered[pidx] = true;
                        }
                    }
                }
                _ => {}
            }
        }
        if !covered.iter().all(|&c| c) {
            return None;
        }
    }

    let mut guard_heads: Vec<G> = Vec::new();
    for step in pre_steps.iter().chain(post_steps.iter()) {
        if let PrePostStep::TargetGuard { template, .. } = step {
            if let CanonicalTerm::Global(g) = template.application_spine().0 {
                if !guard_heads.contains(g) {
                    guard_heads.push(g.clone());
                }
            }
        }
    }

    Some(InductionSchema {
        source,
        param_tys,
        param_slots,
        p_slot,
        num_param_guards,
        pre_steps,
        num_obligations: obligation_leaf_kinds.len(),
        post_steps,
        obligation_leaf_kinds,
        has_pred_guard: pred_guard_count > 0,
        num_target_guards,
        is_strong,
        ctor_heads,
        guard_heads,
    })
}

/// Parse a 2-ary relational induction schema concluding `P @ x1 @ x2` where
/// `P : Set -> Set -> Prop` (e.g. Isabelle `trancl_induct`/`rtrancl_induct`, Coq
/// `Permutation_ind`/`Forall2_ind`/`le_ind`). Purely syntactic (zero hardcoded symbol names).
pub(in crate::engines) fn parse_binary_rel_ind_schema<G: Clone + Eq>(
    source: FactRef,
    formula: &CanonicalTerm<G>,
    set_set_to_prop: &CoreType,
) -> Option<BinaryRelIndSchema<G>> {
    if is_guarded_ho_cong_axiom(formula) {
        return None;
    }
    enum RawStep<'a, G> {
        Forall { slot: usize, ty: &'a CoreType },
        Imp { depth: usize, ant: &'a CanonicalTerm<G> },
    }
    let mut raw_steps: Vec<RawStep<'_, G>> = Vec::new();
    let mut binder_tys: Vec<&CoreType> = Vec::new();
    let mut cur = formula;
    let mut d = 0usize;

    for _ in 0..MAX_SCHEMA_STEPS {
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                raw_steps.push(RawStep::Forall { slot: d, ty });
                binder_tys.push(ty);
                d += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(ant, rest) => {
                raw_steps.push(RawStep::Imp {
                    depth: d,
                    ant: ant.as_ref(),
                });
                cur = rest.as_ref();
            }
            _ => break,
        }
    }

    if d < 3 || d > MAX_PARAM_BINDERS + 3 {
        return None;
    }
    let CanonicalTerm::App(concl_f1, concl_x2) = cur else {
        return None;
    };
    let CanonicalTerm::App(concl_p, concl_x1) = concl_f1.as_ref() else {
        return None;
    };
    let (
        CanonicalTerm::Bound(p_end),
        CanonicalTerm::Bound(x1_end),
        CanonicalTerm::Bound(x2_end),
    ) = (concl_p.as_ref(), concl_x1.as_ref(), concl_x2.as_ref())
    else {
        return None;
    };
    if *p_end >= d || *x1_end >= d || *x2_end >= d {
        return None;
    }
    let p_slot = d - 1 - *p_end;
    let x1_slot = d - 1 - *x1_end;
    let x2_slot = d - 1 - *x2_end;
    if p_slot == x1_slot || p_slot == x2_slot || x1_slot == x2_slot {
        return None;
    }
    if binder_tys[p_slot] != set_set_to_prop
        || *binder_tys[x1_slot] != CoreType::Set
        || *binder_tys[x2_slot] != CoreType::Set
    {
        return None;
    }

    let mut param_tys: Vec<CoreType> = Vec::new();
    let mut param_slots: Vec<usize> = Vec::new();
    let mut num_param_guards = 0usize;
    let mut pre_steps: Vec<BinaryPrePostStep<G>> = Vec::new();
    let mut post_steps: Vec<BinaryPrePostStep<G>> = Vec::new();
    let mut raw_obligations: Vec<(&CanonicalTerm<G>, usize)> = Vec::new();
    let mut num_target_guards = 0usize;
    let mut seen_obligation = false;
    let mut in_post = false;

    for ev in raw_steps {
        match ev {
            RawStep::Forall { slot, ty } => {
                if slot == p_slot {
                    if seen_obligation {
                        return None;
                    }
                    pre_steps.push(BinaryPrePostStep::ForallP);
                } else if slot == x1_slot || slot == x2_slot {
                    let target_index = usize::from(slot == x2_slot);
                    if seen_obligation {
                        in_post = true;
                        post_steps.push(BinaryPrePostStep::ForallTarget { target_index });
                    } else {
                        pre_steps.push(BinaryPrePostStep::ForallTarget { target_index });
                    }
                } else {
                    if seen_obligation || param_tys.len() >= MAX_PARAM_BINDERS {
                        return None;
                    }
                    let pidx = param_tys.len();
                    param_tys.push(ty.clone());
                    param_slots.push(slot);
                    pre_steps.push(BinaryPrePostStep::ForallParam { param_index: pidx });
                }
            }
            RawStep::Imp { depth, ant } => {
                let p_idx = (p_slot < depth).then(|| depth - 1 - p_slot);
                let x1_idx = (x1_slot < depth).then(|| depth - 1 - x1_slot);
                let x2_idx = (x2_slot < depth).then(|| depth - 1 - x2_slot);
                let mentions_p = p_idx.is_some_and(|pi| has_free_bound(ant, pi));
                let mentions_x = x1_idx.is_some_and(|xi| has_free_bound(ant, xi))
                    || x2_idx.is_some_and(|xi| has_free_bound(ant, xi));
                if mentions_p {
                    if in_post || mentions_x || raw_obligations.len() >= 4 {
                        return None;
                    }
                    if term_size_bounded(ant, 513) > 512 {
                        return None;
                    }
                    seen_obligation = true;
                    raw_obligations.push((ant, p_idx?));
                } else if mentions_x {
                    if term_size_bounded(ant, MAX_GUARD_SIZE + 1) > MAX_GUARD_SIZE {
                        return None;
                    }
                    let step = BinaryPrePostStep::TargetGuard {
                        guard_index: num_target_guards,
                        template: ant.clone(),
                        depth_at_guard: depth,
                    };
                    num_target_guards += 1;
                    if seen_obligation {
                        in_post = true;
                        post_steps.push(step);
                    } else {
                        pre_steps.push(step);
                    }
                } else if !seen_obligation
                    && !param_slots.is_empty()
                    && num_param_guards < MAX_PARAM_BINDERS
                    && term_size_bounded(ant, MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE
                    && param_slots
                        .iter()
                        .any(|&ps| ps < depth && has_free_bound(ant, depth - 1 - ps))
                {
                    pre_steps.push(BinaryPrePostStep::ParamGuard {
                        guard_index: num_param_guards,
                        template: ant.clone(),
                        depth_at_guard: depth,
                    });
                    num_param_guards += 1;
                } else {
                    return None;
                }
            }
        }
    }

    if raw_obligations.is_empty() || num_target_guards == 0 {
        return None;
    }

    let mut obligation_leaf_kinds: Vec<Vec<LeafKind>> = Vec::with_capacity(raw_obligations.len());
    let mut total_branches = 0usize;
    let mut pred_guard_count = 0usize;
    let mut base_count = 0usize;
    let mut step_count = 0usize;
    let mut strong_count = 0usize;

    for (ant, p_idx) in raw_obligations {
        let mut leaves: Vec<&CanonicalTerm<G>> = Vec::new();
        flatten_conj_refs(ant, 0, &mut leaves);
        let mut kinds = Vec::with_capacity(leaves.len());
        for leaf in leaves {
            let (kind, is_strong_wf) = classify_binary_ind_branch(leaf, p_idx)?;
            match kind {
                LeafKind::PredGuard => {
                    pred_guard_count += 1;
                    if pred_guard_count > 2 {
                        return None;
                    }
                }
                LeafKind::Base => {
                    total_branches += 1;
                    base_count += 1;
                }
                LeafKind::Step => {
                    total_branches += 1;
                    step_count += 1;
                    if is_strong_wf {
                        strong_count += 1;
                    }
                }
            }
            if total_branches > MAX_SCHEMA_BRANCHES {
                return None;
            }
            kinds.push(kind);
        }
        obligation_leaf_kinds.push(kinds);
    }

    let is_strong = strong_count >= 1 && base_count == 0;
    if !is_strong && (total_branches < 2 || base_count == 0 || step_count == 0) {
        return None;
    }

    // Require every parameter slot and both target slots `(x1, x2)` to be covered by guards
    // so relational instances `(x1, x2, params)` are deterministically inferable from `GuardLookup`.
    let mut cov_params = vec![false; param_slots.len()];
    let mut cov_x = [false; 2];
    for step in pre_steps.iter().chain(post_steps.iter()) {
        match step {
            BinaryPrePostStep::ParamGuard {
                template,
                depth_at_guard,
                ..
            }
            | BinaryPrePostStep::TargetGuard {
                template,
                depth_at_guard,
                ..
            } => {
                for (pidx, &pslot) in param_slots.iter().enumerate() {
                    if pslot < *depth_at_guard
                        && has_free_bound(template, *depth_at_guard - 1 - pslot)
                    {
                        cov_params[pidx] = true;
                    }
                }
                for (ti, &xslot) in [x1_slot, x2_slot].iter().enumerate() {
                    if xslot < *depth_at_guard
                        && has_free_bound(template, *depth_at_guard - 1 - xslot)
                    {
                        cov_x[ti] = true;
                    }
                }
            }
            _ => {}
        }
    }
    if !cov_params.iter().all(|&c| c) || !cov_x[0] || !cov_x[1] {
        return None;
    }

    Some(BinaryRelIndSchema {
        source,
        param_tys,
        param_slots,
        x_slots: [x1_slot, x2_slot],
        p_slot,
        num_param_guards,
        pre_steps,
        num_obligations: obligation_leaf_kinds.len(),
        post_steps,
        obligation_leaf_kinds,
        num_target_guards,
        is_strong,
    })
}

fn classify_binary_ind_branch<G>(
    branch: &CanonicalTerm<G>,
    p_idx: usize,
) -> Option<(LeafKind, bool)> {
    if let CanonicalTerm::App(f, a) = branch {
        if matches!(a.as_ref(), CanonicalTerm::Bound(pi) if *pi == p_idx)
            && matches!(f.application_spine().0, CanonicalTerm::Global(_))
            && !has_free_bound(f, p_idx)
        {
            return Some((LeafKind::PredGuard, false));
        }
    }
    let mut cur = branch;
    let mut extra_binders = 0usize;
    let mut has_ih = false;
    let mut has_quant_ih = false;
    for _ in 0..20 {
        match cur {
            CanonicalTerm::Forall(CoreType::Set, body) if extra_binders < 8 => {
                extra_binders += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(ant, rest) => {
                let p_here = p_idx + extra_binders;
                if has_free_bound(ant, p_here) {
                    has_ih = true;
                    if crate::dag::any([ant.as_ref()], |n| {
                        matches!(n, CanonicalTerm::Forall(CoreType::Set, _))
                    }) {
                        has_quant_ih = true;
                    }
                }
                cur = rest.as_ref();
            }
            _ => break,
        }
    }
    let p_here = p_idx + extra_binders;
    let CanonicalTerm::App(head_arg1, arg2) = cur else {
        return None;
    };
    let CanonicalTerm::App(head, arg1) = head_arg1.as_ref() else {
        return None;
    };
    if !matches!(head.as_ref(), CanonicalTerm::Bound(pi) if *pi == p_here) {
        return None;
    }
    if has_free_bound(arg1, p_here) || has_free_bound(arg2, p_here) {
        return None;
    }
    let is_strong_wf = has_quant_ih && extra_binders >= 1;
    let kind = if has_ih { LeafKind::Step } else { LeafKind::Base };
    Some((kind, is_strong_wf))
}

fn flatten_conj_refs<'a, G>(
    node: &'a CanonicalTerm<G>,
    depth: usize,
    out: &mut Vec<&'a CanonicalTerm<G>>,
) {
    if depth < 4 {
        if let Some((_, a, b)) = extract_conj(node) {
            flatten_conj_refs(a, depth + 1, out);
            flatten_conj_refs(b, depth + 1, out);
            return;
        }
    }
    out.push(node);
}

/// Returns `Some((kind, is_strong_wf, ctor_head))`:
/// - Predicate-compatibility guard (`Proper(R, P)` with rigid `Global` head): `(PredGuard, false, None)`
/// - Standard base branch: `(Base, false, ctor_head)`
/// - Standard or biconditional (`P @ x <=> P @ S(x)`) recursive step branch: `(Step, false, ctor_head)`
/// - Strong/well-founded step branch (`∀x. guards => (∀y. ... => P @ y) => P @ x`): `(Step, true, None)`
fn classify_ind_branch<G: Clone>(
    branch: &CanonicalTerm<G>,
    p_idx: usize,
) -> Option<(LeafKind, bool, Option<G>)> {
    if let CanonicalTerm::App(f, a) = branch {
        if matches!(a.as_ref(), CanonicalTerm::Bound(pi) if *pi == p_idx)
            && matches!(f.application_spine().0, CanonicalTerm::Global(_))
            && !has_free_bound(f, p_idx)
        {
            return Some((LeafKind::PredGuard, false, None));
        }
    }
    let mut cur = branch;
    let mut extra_binders = 0usize;
    let mut has_ih = false;
    let mut has_quant_ih = false;
    for _ in 0..16 {
        match cur {
            CanonicalTerm::Forall(CoreType::Set, body) if extra_binders < 6 => {
                extra_binders += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(ant, rest) => {
                let p_here = p_idx + extra_binders;
                if has_free_bound(ant, p_here) {
                    has_ih = true;
                    if crate::dag::any([ant.as_ref()], |n| {
                        matches!(n, CanonicalTerm::Forall(CoreType::Set, _))
                    }) {
                        has_quant_ih = true;
                    }
                }
                cur = rest.as_ref();
            }
            _ => break,
        }
    }
    let p_here = p_idx + extra_binders;
    if !has_ih && extra_binders >= 1 {
        if let CanonicalTerm::Eq(CoreType::Prop, l, r) = cur {
            for (var_side, ctor_side) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
                if let (
                    CanonicalTerm::App(vh, va),
                    CanonicalTerm::App(ch, ca),
                ) = (var_side, ctor_side)
                {
                    if matches!(vh.as_ref(), CanonicalTerm::Bound(pi) if *pi == p_here)
                        && matches!(va.as_ref(), CanonicalTerm::Bound(bi) if *bi < extra_binders)
                        && matches!(ch.as_ref(), CanonicalTerm::Bound(pi) if *pi == p_here)
                        && !has_free_bound(ca, p_here)
                    {
                        if let CanonicalTerm::Global(g) = ca.application_spine().0 {
                            return Some((LeafKind::Step, false, Some(g.clone())));
                        }
                    }
                }
            }
        }
    }
    let CanonicalTerm::App(head, ctor_arg) = cur else {
        return None;
    };
    if !matches!(head.as_ref(), CanonicalTerm::Bound(pi) if *pi == p_here) {
        return None;
    }
    if has_free_bound(ctor_arg, p_here) {
        return None;
    }
    let ctor_head = match ctor_arg.application_spine().0 {
        CanonicalTerm::Global(g) => Some(g.clone()),
        _ => None,
    };
    let is_strong_wf = has_quant_ih && extra_binders >= 1;
    let kind = if has_ih { LeafKind::Step } else { LeafKind::Base };
    Some((kind, is_strong_wf, ctor_head))
}

/// Discover `(function_head, arg_index)` positions where constructors of `schema` appear
/// in problem equations/axioms (Vampire/Zipperposition active recursive position heuristic).
fn collect_recursive_positions<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[crate::SolverPremise<'_, G>],
    taut_flags: &[bool],
    schema: &InductionSchema<G>,
    budget: &mut BudgetTracker,
) -> BTreeSet<(G, usize)> {
    let mut positions: BTreeSet<(G, usize)> = BTreeSet::new();
    if schema.ctor_heads.is_empty() {
        return positions;
    }
    let mut credit = 0usize;
    let scan_formula = |root: &CanonicalTerm<G>,
                        positions: &mut BTreeSet<(G, usize)>,
                        budget: &mut BudgetTracker,
                        credit: &mut usize| {
        crate::dag::scoped(root, 0, |node, _| {
            budget.prepay(1, credit).then_some(())?;
            if let CanonicalTerm::App(_, _) = node {
                let (head, args) = node.application_spine();
                if let CanonicalTerm::Global(f) = head {
                    if args.len() <= 4
                        && !schema.ctor_heads.contains(f)
                        && !schema.guard_heads.contains(f)
                    {
                        for (k, arg) in args.iter().enumerate() {
                            if let CanonicalTerm::Global(c) = arg.application_spine().0 {
                                if schema.ctor_heads.contains(c) {
                                    positions.insert((f.clone(), k));
                                }
                            }
                        }
                    }
                }
            }
            Some(())
        });
    };
    for h in ctx.hypotheses().iter().take(24) {
        if !budget.prepay(1, &mut credit) {
            break;
        }
        scan_formula(h.term(), &mut positions, budget, &mut credit);
    }
    let mut scanned = 0usize;
    for (ix, p) in premises.iter().enumerate() {
        if scanned >= 96 || !budget.prepay(1, &mut credit) {
            break;
        }
        if taut_flags.get(ix).copied().unwrap_or(false) {
            continue;
        }
        // Skip the induction schema itself so `P @ ctor` isn't scanned (already `Bound` anyway).
        if schema.source == FactRef::Premise(ix) {
            continue;
        }
        scanned += 1;
        scan_formula(p.fact.term(), &mut positions, budget, &mut credit);
    }
    positions
}

/// Score how strongly `target` occupies active recursive positions in `goal` (higher = better).
fn score_target_recursive_positions<G: Clone + Ord>(
    goal: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    rec_positions: &BTreeSet<(G, usize)>,
) -> usize {
    if rec_positions.is_empty() {
        return 0;
    }
    let mut score = 0usize;
    let mut visits = 0usize;
    let mut stack = vec![(goal, 0usize)];
    while let Some((node, d)) = stack.pop() {
        visits += 1;
        if visits > 256 {
            break;
        }
        if let CanonicalTerm::App(_, _) = node {
            let (head, args) = node.application_spine();
            if let CanonicalTerm::Global(f) = head {
                for (k, arg) in args.iter().enumerate() {
                    if rec_positions.contains(&(f.clone(), k)) {
                        if let Some(unsh) = unshift_canonical(arg, d, 0) {
                            if &unsh == target {
                                score += 2;
                                continue;
                            }
                        }
                        if contains_term(arg, target, d) {
                            score += 1;
                        }
                    }
                }
            }
            // Push only the spine arguments and non-`App` head (never partial `App` prefixes)
            // so earlier arguments are not over-counted by arity factor!
            for arg in args.into_iter().rev() {
                stack.push((arg, d));
            }
            if !matches!(head, CanonicalTerm::App(_, _)) {
                stack.push((head, d));
            }
            continue;
        }
        match node {
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b, d));
                stack.push((a, d));
            }
            CanonicalTerm::Not(a) => stack.push((a, d)),
            CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push((a, d + 1)),
            _ => {}
        }
    }
    score
}

/// Substitute `slot_vals[0..cur_d]` (indexed by 0-based outer `Forall` slot, where slot 0 is
/// outermost `Bound(cur_d - 1)` and slot `cur_d - 1` is innermost `Bound(0)`) into `term`.
/// Any free binder `Bound(bi)` with `bi >= cur_d` shifts down by `cur_d` into `ctx`.
pub(in crate::engines) fn substitute_outer_slots<G: Clone>(
    term: &CanonicalTerm<G>,
    cur_d: usize,
    slot_vals: &[Option<&CanonicalTerm<G>>],
) -> Option<CanonicalTerm<G>> {
    fn go<G: Clone>(
        node: &CanonicalTerm<G>,
        cur_d: usize,
        inner_d: usize,
        slot_vals: &[Option<&CanonicalTerm<G>>],
    ) -> Option<CanonicalTerm<G>> {
        if inner_d > 32 {
            return None;
        }
        use CanonicalTerm::*;
        Some(match node {
            Bound(bi) => {
                if *bi < inner_d {
                    Bound(*bi)
                } else if *bi < inner_d + cur_d {
                    let slot = cur_d - 1 - (*bi - inner_d);
                    let val = (*slot_vals.get(slot)?)?;
                    felix_core::shift_canonical(inner_d, 0, val)
                } else {
                    Bound(*bi - cur_d)
                }
            }
            Global(g) => Global(g.clone()),
            Intrinsic(tag) => Intrinsic(*tag),
            LogicalSelect(ty) => LogicalSelect(ty.clone()),
            OpaqueInteger(n) => OpaqueInteger(n.clone()),
            Truth => Truth,
            Falsum => Falsum,
            App(f, a) => App(
                Arc::new(go(f, cur_d, inner_d, slot_vals)?),
                Arc::new(go(a, cur_d, inner_d, slot_vals)?),
            ),
            Not(a) => Not(Arc::new(go(a, cur_d, inner_d, slot_vals)?)),
            And(a, b) => And(
                Arc::new(go(a, cur_d, inner_d, slot_vals)?),
                Arc::new(go(b, cur_d, inner_d, slot_vals)?),
            ),
            Or(a, b) => Or(
                Arc::new(go(a, cur_d, inner_d, slot_vals)?),
                Arc::new(go(b, cur_d, inner_d, slot_vals)?),
            ),
            Imp(a, b) => Imp(
                Arc::new(go(a, cur_d, inner_d, slot_vals)?),
                Arc::new(go(b, cur_d, inner_d, slot_vals)?),
            ),
            Eq(ty, a, b) => Eq(
                ty.clone(),
                Arc::new(go(a, cur_d, inner_d, slot_vals)?),
                Arc::new(go(b, cur_d, inner_d, slot_vals)?),
            ),
            Lam(ty, b) => Lam(ty.clone(), Arc::new(go(b, cur_d, inner_d + 1, slot_vals)?)),
            Forall(ty, b) => Forall(ty.clone(), Arc::new(go(b, cur_d, inner_d + 1, slot_vals)?)),
            Exists(ty, b) => Exists(ty.clone(), Arc::new(go(b, cur_d, inner_d + 1, slot_vals)?)),
        })
    }
    go(term, cur_d, 0, slot_vals)
}

/// Structurally match guard `template` (with `cur_d` outer `Forall` slots) against `fact`
/// living in `ctx`, populating unknown parameter slots in `slots` while respecting existing ones.
fn match_outer_slots<G: Clone + Eq>(
    template: &CanonicalTerm<G>,
    cur_d: usize,
    fact: &CanonicalTerm<G>,
    p_slot: Option<usize>,
    slots: &mut [Option<CanonicalTerm<G>>],
) -> bool {
    fn go<G: Clone + Eq>(
        pat: &CanonicalTerm<G>,
        tgt: &CanonicalTerm<G>,
        cur_d: usize,
        inner_d: usize,
        p_slot: Option<usize>,
        slots: &mut [Option<CanonicalTerm<G>>],
    ) -> bool {
        if inner_d > 32 {
            return false;
        }
        use CanonicalTerm::*;
        match pat {
            Bound(bi) => {
                if *bi < inner_d {
                    matches!(tgt, Bound(tj) if *tj == *bi)
                } else if *bi < inner_d + cur_d {
                    let slot = cur_d - 1 - (*bi - inner_d);
                    if p_slot == Some(slot) || slot >= slots.len() {
                        return false;
                    }
                    let Some(val) = unshift_canonical(tgt, inner_d, 0) else {
                        return false;
                    };
                    if let Some(prev) = &slots[slot] {
                        prev == &val
                    } else {
                        slots[slot] = Some(val);
                        true
                    }
                } else {
                    matches!(tgt, Bound(tj) if *tj == *bi - cur_d)
                }
            }
            Global(g1) => matches!(tgt, Global(g2) if g1 == g2),
            Intrinsic(t1) => matches!(tgt, Intrinsic(t2) if t1 == t2),
            LogicalSelect(ty1) => matches!(tgt, LogicalSelect(ty2) if ty1 == ty2),
            OpaqueInteger(n1) => matches!(tgt, OpaqueInteger(n2) if n1 == n2),
            Truth => matches!(tgt, Truth),
            Falsum => matches!(tgt, Falsum),
            App(f1, a1) => {
                matches!(tgt, App(f2, a2) if go(f1, f2, cur_d, inner_d, p_slot, slots) && go(a1, a2, cur_d, inner_d, p_slot, slots))
            }
            Not(a1) => matches!(tgt, Not(a2) if go(a1, a2, cur_d, inner_d, p_slot, slots)),
            And(a1, b1) => {
                matches!(tgt, And(a2, b2) if go(a1, a2, cur_d, inner_d, p_slot, slots) && go(b1, b2, cur_d, inner_d, p_slot, slots))
            }
            Or(a1, b1) => {
                matches!(tgt, Or(a2, b2) if go(a1, a2, cur_d, inner_d, p_slot, slots) && go(b1, b2, cur_d, inner_d, p_slot, slots))
            }
            Imp(a1, b1) => {
                matches!(tgt, Imp(a2, b2) if go(a1, a2, cur_d, inner_d, p_slot, slots) && go(b1, b2, cur_d, inner_d, p_slot, slots))
            }
            Eq(ty1, a1, b1) => {
                matches!(tgt, Eq(ty2, a2, b2) if ty1 == ty2 && go(a1, a2, cur_d, inner_d, p_slot, slots) && go(b1, b2, cur_d, inner_d, p_slot, slots))
            }
            Lam(ty1, b1) => {
                matches!(tgt, Lam(ty2, b2) if ty1 == ty2 && go(b1, b2, cur_d, inner_d + 1, p_slot, slots))
            }
            Forall(ty1, b1) => {
                matches!(tgt, Forall(ty2, b2) if ty1 == ty2 && go(b1, b2, cur_d, inner_d + 1, p_slot, slots))
            }
            Exists(ty1, b1) => {
                matches!(tgt, Exists(ty2, b2) if ty1 == ty2 && go(b1, b2, cur_d, inner_d + 1, p_slot, slots))
            }
        }
    }
    go(template, fact, cur_d, 0, p_slot, slots)
}

pub(in crate::engines) struct GuardLookup<'a, G> {
    hyps: BTreeMap<&'a CanonicalTerm<G>, FactRef>,
    closed_prems: BTreeMap<&'a CanonicalTerm<G>, usize>,
}

impl<'a, G: Clone + Ord> GuardLookup<'a, G> {
    pub(in crate::engines) fn build(
        ctx: &'a ProofContext<G>,
        premises: &'a [crate::SolverPremise<'a, G>],
        taut_flags: &[bool],
        budget: &mut BudgetTracker,
        credit: &mut usize,
    ) -> Self {
        let mut hyps = BTreeMap::new();
        for (ix, h) in ctx.hypotheses().iter().enumerate() {
            if !budget.prepay(1, credit) {
                break;
            }
            if term_size_bounded(h.term(), MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE {
                hyps.entry(h.term()).or_insert_with(|| hyp_ref(ctx, ix));
            }
        }
        let mut closed_prems = BTreeMap::new();
        for (ix, p) in premises.iter().enumerate() {
            if !budget.prepay(1, credit) {
                break;
            }
            if taut_flags.get(ix).copied().unwrap_or(false) {
                continue;
            }
            if term_size_bounded(p.fact.term(), MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE {
                closed_prems.entry(p.fact.term()).or_insert(ix);
            }
        }
        Self { hyps, closed_prems }
    }

    pub(in crate::engines) fn find(&self, ctx: &ProofContext<G>, term: &CanonicalTerm<G>) -> Option<FactRef> {
        if let Some(&h_ref) = self.hyps.get(term) {
            return Some(h_ref);
        }
        // Premises are closed terms (no free ambient `Bound` vars).
        let depth = ctx.types().len();
        let is_closed = depth == 0 || unshift_canonical(term, depth, 0).is_some();
        if is_closed {
            if let Some(&p_ix) = self.closed_prems.get(term) {
                return Some(FactRef::Premise(p_ix));
            }
        }
        None
    }

    fn iter_facts(&self) -> impl Iterator<Item = &'a CanonicalTerm<G>> + '_ {
        self.hyps.keys().copied().chain(self.closed_prems.keys().copied())
    }
}

pub(in crate::engines) struct MatchedSchemaGuards<G> {
    pub param_vals: Vec<CanonicalTerm<G>>,
    pub param_guard_refs: Vec<FactRef>,
    pub target_guard_refs: Vec<FactRef>,
    pub target_guard_terms: Vec<CanonicalTerm<G>>,
}

fn verify_schema_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    lookup: &GuardLookup<'_, G>,
    schema: &InductionSchema<G>,
    param_vals: Vec<CanonicalTerm<G>>,
    target: &CanonicalTerm<G>,
) -> Option<MatchedSchemaGuards<G>> {
    for (pv, pty) in param_vals.iter().zip(schema.param_tys.iter()) {
        let sc = ctx.scoped_term(pv).ok()?;
        if sc.core_type() != pty {
            return None;
        }
    }
    let mut param_guard_refs = vec![FactRef::Premise(0); schema.num_param_guards];
    let mut target_guard_refs = vec![FactRef::Premise(0); schema.num_target_guards];
    let mut target_guard_terms = Vec::with_capacity(schema.num_target_guards);
    for step in schema.pre_steps.iter().chain(schema.post_steps.iter()) {
        match step {
            PrePostStep::ParamGuard {
                guard_index,
                template,
                depth_at_guard,
            } => {
                let mut vals: Vec<Option<&CanonicalTerm<G>>> = vec![None; *depth_at_guard];
                for (&pslot, pv) in schema.param_slots.iter().zip(param_vals.iter()) {
                    if pslot < *depth_at_guard {
                        vals[pslot] = Some(pv);
                    }
                }
                let guard_t = substitute_outer_slots(template, *depth_at_guard, &vals)?;
                if ctx.scoped_term(&guard_t).is_err() {
                    return None;
                }
                param_guard_refs[*guard_index] = lookup.find(ctx, &guard_t)?;
            }
            PrePostStep::TargetGuard {
                guard_index,
                template,
                depth_at_guard,
                x_slot,
                ..
            } => {
                let mut vals: Vec<Option<&CanonicalTerm<G>>> = vec![None; *depth_at_guard];
                for (&pslot, pv) in schema.param_slots.iter().zip(param_vals.iter()) {
                    if pslot < *depth_at_guard {
                        vals[pslot] = Some(pv);
                    }
                }
                if *x_slot < *depth_at_guard {
                    vals[*x_slot] = Some(target);
                }
                let guard_t = substitute_outer_slots(template, *depth_at_guard, &vals)?;
                if ctx.scoped_term(&guard_t).is_err() {
                    return None;
                }
                target_guard_refs[*guard_index] = lookup.find(ctx, &guard_t)?;
                target_guard_terms.push(guard_t);
            }
            _ => {}
        }
    }
    Some(MatchedSchemaGuards {
        param_vals,
        param_guard_refs,
        target_guard_refs,
        target_guard_terms,
    })
}

pub(in crate::engines) fn match_schema_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    lookup: &GuardLookup<'_, G>,
    schema: &InductionSchema<G>,
    target: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Vec<MatchedSchemaGuards<G>> {
    if schema.param_tys.is_empty() {
        return verify_schema_guards(ctx, lookup, schema, Vec::new(), target)
            .into_iter()
            .collect();
    }
    let k = schema.param_tys.len();
    let mut partials: Vec<Vec<Option<CanonicalTerm<G>>>> = vec![vec![None; k]];

    // Step A: solve parameter slots from `ParamGuard` templates (e.g. `WF(R)`, `class_ccpo`).
    for step in &schema.pre_steps {
        let PrePostStep::ParamGuard {
            template,
            depth_at_guard,
            ..
        } = step
        else {
            continue;
        };
        let p_opt = (schema.p_slot < *depth_at_guard).then_some(schema.p_slot);
        let mut next: Vec<Vec<Option<CanonicalTerm<G>>>> = Vec::new();
        for p in &partials {
            for fact in lookup.iter_facts().take(256) {
                if !budget.prepay(1, credit) {
                    return Vec::new();
                }
                let mut slots = vec![None; *depth_at_guard];
                for (i, &pslot) in schema.param_slots.iter().enumerate() {
                    if pslot < *depth_at_guard {
                        slots[pslot] = p[i].clone();
                    }
                }
                if match_outer_slots(template, *depth_at_guard, fact, p_opt, &mut slots) {
                    let mut cand = p.clone();
                    for (i, &pslot) in schema.param_slots.iter().enumerate() {
                        if pslot < *depth_at_guard {
                            cand[i] = slots[pslot].clone();
                        }
                    }
                    if !next.contains(&cand) {
                        next.push(cand);
                        if next.len() >= 8 {
                            break;
                        }
                    }
                }
            }
            if next.len() >= 8 {
                break;
            }
        }
        partials = next;
        if partials.is_empty() {
            return Vec::new();
        }
    }

    // Step B: solve remaining parameter slots from parameter-bearing `TargetGuard` templates
    // (e.g. `Sorted(R, l)` or `member(x, iterates(Sup, le, f))`), binding `x_slot` to `target`.
    for step in schema.pre_steps.iter().chain(schema.post_steps.iter()) {
        let PrePostStep::TargetGuard {
            template,
            depth_at_guard,
            p_slot,
            x_slot,
            ..
        } = step
        else {
            continue;
        };
        let mentions_param = schema.param_slots.iter().any(|&pslot| {
            pslot < *depth_at_guard && has_free_bound(template, *depth_at_guard - 1 - pslot)
        });
        if !mentions_param {
            continue;
        }
        let mut next: Vec<Vec<Option<CanonicalTerm<G>>>> = Vec::new();
        for p in &partials {
            for fact in lookup.iter_facts().take(256) {
                if !budget.prepay(1, credit) {
                    return Vec::new();
                }
                let mut slots = vec![None; *depth_at_guard];
                for (i, &pslot) in schema.param_slots.iter().enumerate() {
                    if pslot < *depth_at_guard {
                        slots[pslot] = p[i].clone();
                    }
                }
                if *x_slot < *depth_at_guard {
                    slots[*x_slot] = Some(target.clone());
                }
                if match_outer_slots(template, *depth_at_guard, fact, *p_slot, &mut slots) {
                    let mut cand = p.clone();
                    for (i, &pslot) in schema.param_slots.iter().enumerate() {
                        if pslot < *depth_at_guard {
                            cand[i] = slots[pslot].clone();
                        }
                    }
                    if !next.contains(&cand) {
                        next.push(cand);
                        if next.len() >= 8 {
                            break;
                        }
                    }
                }
            }
            if next.len() >= 8 {
                break;
            }
        }
        partials = next;
        if partials.is_empty() {
            return Vec::new();
        }
    }

    let mut out = Vec::new();
    for p in partials {
        let Some(vals) = p.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        if let Some(m) = verify_schema_guards(ctx, lookup, schema, vals, target) {
            out.push(m);
            if out.len() >= 4 {
                break;
            }
        }
    }
    out
}

struct MatchedBinaryGuards<G> {
    param_vals: Vec<CanonicalTerm<G>>,
    param_guard_refs: Vec<FactRef>,
    targets: [CanonicalTerm<G>; 2],
    target_guard_refs: Vec<FactRef>,
    target_guard_terms: Vec<CanonicalTerm<G>>,
}

fn verify_binary_schema_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    lookup: &GuardLookup<'_, G>,
    schema: &BinaryRelIndSchema<G>,
    param_vals: Vec<CanonicalTerm<G>>,
    targets: [CanonicalTerm<G>; 2],
) -> Option<MatchedBinaryGuards<G>> {
    for t in &targets {
        let sc = ctx.scoped_term(t).ok()?;
        if *sc.core_type() != CoreType::Set {
            return None;
        }
    }
    for (pv, pty) in param_vals.iter().zip(schema.param_tys.iter()) {
        let sc = ctx.scoped_term(pv).ok()?;
        if sc.core_type() != pty {
            return None;
        }
    }
    let mut param_guard_refs = vec![FactRef::Premise(0); schema.num_param_guards];
    let mut target_guard_refs = vec![FactRef::Premise(0); schema.num_target_guards];
    let mut target_guard_terms = Vec::with_capacity(schema.num_target_guards);
    for step in schema.pre_steps.iter().chain(schema.post_steps.iter()) {
        match step {
            BinaryPrePostStep::ParamGuard {
                guard_index,
                template,
                depth_at_guard,
            } => {
                let mut vals: Vec<Option<&CanonicalTerm<G>>> = vec![None; *depth_at_guard];
                for (&pslot, pv) in schema.param_slots.iter().zip(param_vals.iter()) {
                    if pslot < *depth_at_guard {
                        vals[pslot] = Some(pv);
                    }
                }
                let guard_t = substitute_outer_slots(template, *depth_at_guard, &vals)?;
                if ctx.scoped_term(&guard_t).is_err() {
                    return None;
                }
                param_guard_refs[*guard_index] = lookup.find(ctx, &guard_t)?;
            }
            BinaryPrePostStep::TargetGuard {
                guard_index,
                template,
                depth_at_guard,
            } => {
                let mut vals: Vec<Option<&CanonicalTerm<G>>> = vec![None; *depth_at_guard];
                for (&pslot, pv) in schema.param_slots.iter().zip(param_vals.iter()) {
                    if pslot < *depth_at_guard {
                        vals[pslot] = Some(pv);
                    }
                }
                for (ti, &xslot) in schema.x_slots.iter().enumerate() {
                    if xslot < *depth_at_guard {
                        vals[xslot] = Some(&targets[ti]);
                    }
                }
                let guard_t = substitute_outer_slots(template, *depth_at_guard, &vals)?;
                if ctx.scoped_term(&guard_t).is_err() {
                    return None;
                }
                target_guard_refs[*guard_index] = lookup.find(ctx, &guard_t)?;
                target_guard_terms.push(guard_t);
            }
            _ => {}
        }
    }
    Some(MatchedBinaryGuards {
        param_vals,
        param_guard_refs,
        targets,
        target_guard_refs,
        target_guard_terms,
    })
}

fn match_binary_schema_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    lookup: &GuardLookup<'_, G>,
    schema: &BinaryRelIndSchema<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Vec<MatchedBinaryGuards<G>> {
    let total_slots = schema
        .param_slots
        .iter()
        .copied()
        .chain(schema.x_slots.iter().copied())
        .chain(std::iter::once(schema.p_slot))
        .max()
        .map_or(0, |m| m + 1);
    let mut partials: Vec<Vec<Option<CanonicalTerm<G>>>> = vec![vec![None; total_slots]];

    // Order guards so multi-slot relational guards (e.g. `member(Pair(x1, x2), trancl(r))`)
    // solve FIRST ahead of unary sort guards (`g_s1(x1)`, `g_s1(x2)`).
    let mut guard_steps: Vec<(&CanonicalTerm<G>, usize, bool, usize)> = Vec::new();
    for step in schema.pre_steps.iter().chain(schema.post_steps.iter()) {
        match step {
            BinaryPrePostStep::ParamGuard {
                template,
                depth_at_guard,
                ..
            }
            | BinaryPrePostStep::TargetGuard {
                template,
                depth_at_guard,
                ..
            } => {
                let is_sort = is_unary_sort_guard(template).is_some();
                let mut distinct = 0usize;
                for s in 0..*depth_at_guard {
                    if s != schema.p_slot && has_free_bound(template, *depth_at_guard - 1 - s) {
                        distinct += 1;
                    }
                }
                guard_steps.push((template, *depth_at_guard, is_sort, distinct));
            }
            _ => {}
        }
    }
    guard_steps.sort_by_key(|&(_, _, is_sort, distinct)| (is_sort, std::cmp::Reverse(distinct)));

    for (template, depth_at_guard, _, _) in guard_steps {
        let p_opt = (schema.p_slot < depth_at_guard).then_some(schema.p_slot);
        let mut next: Vec<Vec<Option<CanonicalTerm<G>>>> = Vec::new();
        for p in &partials {
            for fact in lookup.iter_facts().take(256) {
                if !budget.prepay(1, credit) {
                    return Vec::new();
                }
                let mut slots = vec![None; depth_at_guard];
                for s in 0..depth_at_guard {
                    if s < p.len() {
                        slots[s] = p[s].clone();
                    }
                }
                if match_outer_slots(template, depth_at_guard, fact, p_opt, &mut slots) {
                    let mut cand = p.clone();
                    for (s, v) in slots.into_iter().enumerate() {
                        if s < cand.len() && v.is_some() {
                            cand[s] = v;
                        }
                    }
                    if !next.contains(&cand) {
                        next.push(cand);
                        if next.len() >= 8 {
                            break;
                        }
                    }
                }
            }
            if next.len() >= 8 {
                break;
            }
        }
        partials = next;
        if partials.is_empty() {
            return Vec::new();
        }
    }

    let mut out = Vec::new();
    for p in partials {
        let (Some(t1), Some(t2)) = (
            p.get(schema.x_slots[0]).and_then(|o| o.clone()),
            p.get(schema.x_slots[1]).and_then(|o| o.clone()),
        ) else {
            continue;
        };
        let mut param_vals = Vec::with_capacity(schema.param_slots.len());
        let mut ok = true;
        for &pslot in &schema.param_slots {
            if let Some(v) = p.get(pslot).and_then(|o| o.clone()) {
                param_vals.push(v);
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        if let Some(m) = verify_binary_schema_guards(ctx, lookup, schema, param_vals, [t1, t2]) {
            out.push(m);
            if out.len() >= 4 {
                break;
            }
        }
    }
    out
}

/// Build `λx1:Set. λx2:Set. ∀y_1..y_r:Set. (H_1 => ... => H_q => goal)[t1 := x1, t2 := x2, g_j := y_j]`.
fn build_binary_generalized_pred<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    t1: &CanonicalTerm<G>,
    t2: &CanonicalTerm<G>,
    gen_terms: &[CanonicalTerm<G>],
    guard_terms: &[CanonicalTerm<G>],
) -> Option<CanonicalTerm<G>> {
    let mut body = goal.clone();
    for h in guard_terms.iter().rev() {
        body = CanonicalTerm::Imp(Arc::new(h.clone()), Arc::new(body));
    }
    let (cur1, c1) = match build_leibniz_pred(&body, t1) {
        Some(b) => (b, true),
        None => (felix_core::shift_canonical(1, 0, &body), false),
    };
    let t2_s1 = felix_core::shift_canonical(1, 0, t2);
    let (mut cur, c2) = if t1 == t2 {
        (felix_core::shift_canonical(1, 0, &cur1), false)
    } else {
        match build_leibniz_pred(&cur1, &t2_s1) {
            Some(b) => (b, true),
            None => (felix_core::shift_canonical(1, 0, &cur1), false),
        }
    };
    if !c1 && !c2 {
        return None;
    }
    for (k, g_term) in gen_terms.iter().enumerate() {
        let shifted = felix_core::shift_canonical(k + 2, 0, g_term);
        cur = build_leibniz_pred(&cur, &shifted)?;
    }
    for _ in 0..gen_terms.len() {
        cur = CanonicalTerm::Forall(CoreType::Set, Arc::new(cur));
    }
    let lam = CanonicalTerm::Lam(
        CoreType::Set,
        Arc::new(CanonicalTerm::Lam(CoreType::Set, Arc::new(cur))),
    );
    if term_size_bounded(&lam, MAX_PRED_SIZE + 1) <= MAX_PRED_SIZE && ctx.scoped_term(&lam).is_ok()
    {
        Some(lam)
    } else {
        None
    }
}

/// Detect a `ctor @ x1 @ x2` subterm inside any `TargetGuard` of a binary schema, returning
/// `(ctor_head, outer_guard_head_if_global)`.
fn binary_schema_pair_ctor<G: Clone>(schema: &BinaryRelIndSchema<G>) -> Option<(G, Option<G>)> {
    for step in schema.pre_steps.iter().chain(schema.post_steps.iter()) {
        let BinaryPrePostStep::TargetGuard {
            template,
            depth_at_guard,
            ..
        } = step
        else {
            continue;
        };
        if schema.x_slots[0] >= *depth_at_guard || schema.x_slots[1] >= *depth_at_guard {
            continue;
        }
        let x1_bi = *depth_at_guard - 1 - schema.x_slots[0];
        let x2_bi = *depth_at_guard - 1 - schema.x_slots[1];
        let mut found: Option<G> = None;
        crate::dag::scoped(template, 0, |node, d| {
            if found.is_some() {
                return None;
            }
            if let CanonicalTerm::App(f1, a2) = node {
                if let CanonicalTerm::App(f0, a1) = f1.as_ref() {
                    if let (
                        CanonicalTerm::Global(ctor),
                        CanonicalTerm::Bound(b1),
                        CanonicalTerm::Bound(b2),
                    ) = (f0.as_ref(), a1.as_ref(), a2.as_ref())
                    {
                        if *b1 == x1_bi + d && *b2 == x2_bi + d {
                            found = Some(ctor.clone());
                            return None;
                        }
                    }
                }
            }
            Some(())
        });
        if let Some(ctor) = found {
            let outer_head = match template.application_spine().0 {
                CanonicalTerm::Global(g) => Some(g.clone()),
                _ => None,
            };
            return Some((ctor, outer_head));
        }
    }
    None
}

/// Parse a 2-variable constructor exhaustion axiom of the form:
/// `∀y:Set. [g_y(y) =>] ¬(∀a:Set. [g_a(a) =>] ∀b:Set. [g_b(b) =>] ¬(y = ctor @ a @ b))`
fn parse_pair_exhaustion_axiom<G: Clone + Eq>(
    source: FactRef,
    formula: &CanonicalTerm<G>,
    target_ctor: &G,
) -> Option<PairExhaustionAxiom<G>> {
    let CanonicalTerm::Forall(CoreType::Set, body_y) = formula else {
        return None;
    };
    let (y_guard, rest_y) = match body_y.as_ref() {
        CanonicalTerm::Imp(g, r) if term_size_bounded(g, MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE => {
            (Some(g.as_ref().clone()), r.as_ref())
        }
        other => (None, other),
    };
    let CanonicalTerm::Not(inner_all) = rest_y else {
        return None;
    };
    let CanonicalTerm::Forall(CoreType::Set, body_a) = inner_all.as_ref() else {
        return None;
    };
    let (a_guard, rest_a) = match body_a.as_ref() {
        CanonicalTerm::Imp(g, r)
            if !has_free_bound(g, 1)
                && term_size_bounded(g, MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE =>
        {
            (Some(g.as_ref().clone()), r.as_ref())
        }
        other => (None, other),
    };
    let CanonicalTerm::Forall(CoreType::Set, body_b) = rest_a else {
        return None;
    };
    let (b_guard, rest_b) = match body_b.as_ref() {
        CanonicalTerm::Imp(g, r)
            if !has_free_bound(g, 2)
                && !has_free_bound(g, 1)
                && term_size_bounded(g, MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE =>
        {
            (Some(g.as_ref().clone()), r.as_ref())
        }
        other => (None, other),
    };
    let CanonicalTerm::Not(eq_t) = rest_b else {
        return None;
    };
    let CanonicalTerm::Eq(CoreType::Set, l, r) = eq_t.as_ref() else {
        return None;
    };
    let is_pair = |t: &CanonicalTerm<G>| {
        matches!(
            t,
            CanonicalTerm::App(f1, a2)
                if matches!(a2.as_ref(), CanonicalTerm::Bound(0))
                && matches!(
                    f1.as_ref(),
                    CanonicalTerm::App(f0, a1)
                        if matches!(f0.as_ref(), CanonicalTerm::Global(g) if g == target_ctor)
                        && matches!(a1.as_ref(), CanonicalTerm::Bound(1))
                )
        )
    };
    let eq_flipped = if matches!(l.as_ref(), CanonicalTerm::Bound(2)) && is_pair(r) {
        false
    } else if matches!(r.as_ref(), CanonicalTerm::Bound(2)) && is_pair(l) {
        true
    } else {
        return None;
    };
    Some(PairExhaustionAxiom {
        source,
        ctor_head: target_ctor.clone(),
        y_guard,
        a_guard,
        b_guard,
        eq_flipped,
    })
}

fn find_pair_exhaustion_axiom<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[crate::SolverPremise<'_, G>],
    taut_flags: &[bool],
    ctor: &G,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Option<PairExhaustionAxiom<G>> {
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if !budget.prepay(1, credit) {
            return None;
        }
        if let Some(exh) = parse_pair_exhaustion_axiom(hyp_ref(ctx, ix), h.term(), ctor) {
            return Some(exh);
        }
    }
    for (ix, p) in premises.iter().enumerate() {
        if !budget.prepay(1, credit) {
            return None;
        }
        if taut_flags.get(ix).copied().unwrap_or(false) {
            continue;
        }
        if let Some(exh) = parse_pair_exhaustion_axiom(FactRef::Premise(ix), p.fact.term(), ctor) {
            return Some(exh);
        }
    }
    None
}

fn collect_schemas<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[crate::SolverPremise<'_, G>],
    taut_flags: &[bool],
    has_premise_ind_schema: &mut Option<bool>,
    budget: &mut BudgetTracker,
) -> Vec<CollectedSchema<G>> {
    let set_to_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let set_set_to_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(set_to_prop.clone()));
    let mut schemas = Vec::new();
    let mut unary_cnt = 0usize;
    let mut binary_cnt = 0usize;
    let mut credit = 0usize;

    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if (unary_cnt >= MAX_COLLECTED_SCHEMAS && binary_cnt >= MAX_BINARY_SCHEMAS)
            || !budget.prepay(2, &mut credit)
        {
            break;
        }
        let ht = h.term();
        if !matches!(ht, CanonicalTerm::Forall(_, _)) {
            continue;
        }
        if unary_cnt < MAX_COLLECTED_SCHEMAS {
            if let Some(s) = parse_induction_schema(hyp_ref(ctx, ix), ht, &set_to_prop) {
                unary_cnt += 1;
                schemas.push(CollectedSchema::Unary(s));
                continue;
            }
        }
        if binary_cnt < MAX_BINARY_SCHEMAS {
            if let Some(b) = parse_binary_rel_ind_schema(hyp_ref(ctx, ix), ht, &set_set_to_prop) {
                binary_cnt += 1;
                schemas.push(CollectedSchema::Binary(b));
            }
        }
    }
    if *has_premise_ind_schema == Some(false) {
        return schemas;
    }
    let mut found_in_prems = false;
    let mut scan_completed = true;
    for (ix, p) in premises.iter().enumerate() {
        if unary_cnt >= MAX_COLLECTED_SCHEMAS && binary_cnt >= MAX_BINARY_SCHEMAS {
            scan_completed = false;
            break;
        }
        if !budget.prepay(1, &mut credit) {
            scan_completed = false;
            break;
        }
        if taut_flags.get(ix).copied().unwrap_or(false) {
            continue;
        }
        let pt = p.fact.term();
        if !matches!(pt, CanonicalTerm::Forall(_, _)) {
            continue;
        }
        // Bill extra work before deeper schema inspection.
        if !budget.prepay(2, &mut credit) {
            scan_completed = false;
            break;
        }
        if unary_cnt < MAX_COLLECTED_SCHEMAS {
            if let Some(s) = parse_induction_schema(FactRef::Premise(ix), pt, &set_to_prop) {
                found_in_prems = true;
                unary_cnt += 1;
                schemas.push(CollectedSchema::Unary(s));
                continue;
            }
        }
        if binary_cnt < MAX_BINARY_SCHEMAS {
            if let Some(b) =
                parse_binary_rel_ind_schema(FactRef::Premise(ix), pt, &set_set_to_prop)
            {
                found_in_prems = true;
                binary_cnt += 1;
                schemas.push(CollectedSchema::Binary(b));
            }
        }
    }
    if found_in_prems {
        *has_premise_ind_schema = Some(true);
    } else if scan_completed {
        *has_premise_ind_schema = Some(false);
    }
    schemas
}

fn is_quantifier_free<G>(t: &CanonicalTerm<G>) -> bool {
    !crate::dag::any([t], |n| {
        matches!(
            n,
            CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..) | CanonicalTerm::Lam(..)
        )
    })
}

pub(in crate::engines) fn is_unary_sort_guard<G>(t: &CanonicalTerm<G>) -> Option<&CanonicalTerm<G>> {
    if let CanonicalTerm::App(h, a) = t {
        if matches!(h.as_ref(), CanonicalTerm::Global(_))
            && matches!(a.as_ref(), CanonicalTerm::Bound(_) | CanonicalTerm::Global(_))
        {
            return Some(a.as_ref());
        }
    }
    None
}

/// Classify every syntactic occurrence (left-to-right tree order, bounded to `<= 256` visits)
/// of `target` (at depth `0`) inside `root` as active (`true`) or passive (`false`) with
/// respect to constructor-eliminating recursive positions `rec_positions`.
fn classify_target_occurrences<G: Clone + Ord>(
    root: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    rec_positions: &BTreeSet<(G, usize)>,
) -> Option<Vec<bool>> {
    let rec_heads: BTreeSet<&G> = rec_positions.iter().map(|(f, _)| f).collect();
    let mut occ_active: Vec<bool> = Vec::new();
    let mut visits = 0usize;
    fn walk<G: Clone + Ord>(
        node: &CanonicalTerm<G>,
        target: &CanonicalTerm<G>,
        d: usize,
        active: bool,
        rec_heads: &BTreeSet<&G>,
        rec_positions: &BTreeSet<(G, usize)>,
        occ_active: &mut Vec<bool>,
        visits: &mut usize,
    ) -> bool {
        *visits += 1;
        if *visits > 256 || occ_active.len() > 8 {
            return false;
        }
        if let Some(unsh) = unshift_canonical(node, d, 0) {
            if &unsh == target {
                occ_active.push(active);
                return true;
            }
        }
        if let CanonicalTerm::App(_, _) = node {
            let (head, args) = node.application_spine();
            if !walk(
                head,
                target,
                d,
                active,
                rec_heads,
                rec_positions,
                occ_active,
                visits,
            ) {
                return false;
            }
            let head_rec = match head {
                CanonicalTerm::Global(f) if rec_heads.contains(f) => Some(f),
                _ => None,
            };
            for (k, arg) in args.into_iter().enumerate() {
                let child_active = match head_rec {
                    Some(f) => rec_positions.contains(&(f.clone(), k)),
                    None => active,
                };
                if !walk(
                    arg,
                    target,
                    d,
                    child_active,
                    rec_heads,
                    rec_positions,
                    occ_active,
                    visits,
                ) {
                    return false;
                }
            }
            return true;
        }
        match node {
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                walk(
                    a,
                    target,
                    d,
                    active,
                    rec_heads,
                    rec_positions,
                    occ_active,
                    visits,
                ) && walk(
                    b,
                    target,
                    d,
                    active,
                    rec_heads,
                    rec_positions,
                    occ_active,
                    visits,
                )
            }
            CanonicalTerm::Not(a) => walk(
                a,
                target,
                d,
                active,
                rec_heads,
                rec_positions,
                occ_active,
                visits,
            ),
            CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => walk(
                a,
                target,
                d + 1,
                active,
                rec_heads,
                rec_positions,
                occ_active,
                visits,
            ),
            _ => true,
        }
    }
    walk(
        root,
        target,
        0,
        false,
        &rec_heads,
        rec_positions,
        &mut occ_active,
        &mut visits,
    )
    .then_some(occ_active)
}

/// Shift `goal` by `+1` and replace ONLY the syntactic occurrences of `target` where
/// `mask[i] == true` with `Bound(0)` (the newly introduced λ-binder), using the exact
/// same left-to-right tree traversal order as `classify_target_occurrences`.
fn replace_target_occurrences_s1<G: Clone + Eq>(
    goal: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    mask: &[bool],
) -> Option<CanonicalTerm<G>> {
    let goal_s1 = felix_core::shift_canonical(1, 0, goal);
    let target_s1 = felix_core::shift_canonical(1, 0, target);
    let mut cursor = 0usize;
    let mut changed = false;
    fn walk<G: Clone + Eq>(
        node: &CanonicalTerm<G>,
        target_s1: &CanonicalTerm<G>,
        d: usize,
        mask: &[bool],
        cursor: &mut usize,
        changed: &mut bool,
    ) -> Option<CanonicalTerm<G>> {
        if d > 32 {
            return None;
        }
        if let Some(unsh) = unshift_canonical(node, d, 0) {
            if &unsh == target_s1 {
                let idx = *cursor;
                *cursor += 1;
                if mask.get(idx).copied().unwrap_or(false) {
                    *changed = true;
                    return Some(CanonicalTerm::Bound(d));
                }
                return Some(node.clone());
            }
        }
        if let CanonicalTerm::App(_, _) = node {
            let (head, args) = node.application_spine();
            let mut acc = walk(head, target_s1, d, mask, cursor, changed)?;
            for arg in args {
                let new_arg = walk(arg, target_s1, d, mask, cursor, changed)?;
                acc = CanonicalTerm::App(Arc::new(acc), Arc::new(new_arg));
            }
            return Some(acc);
        }
        Some(match node {
            CanonicalTerm::Not(a) => {
                CanonicalTerm::Not(Arc::new(walk(a, target_s1, d, mask, cursor, changed)?))
            }
            CanonicalTerm::And(a, b) => CanonicalTerm::And(
                Arc::new(walk(a, target_s1, d, mask, cursor, changed)?),
                Arc::new(walk(b, target_s1, d, mask, cursor, changed)?),
            ),
            CanonicalTerm::Or(a, b) => CanonicalTerm::Or(
                Arc::new(walk(a, target_s1, d, mask, cursor, changed)?),
                Arc::new(walk(b, target_s1, d, mask, cursor, changed)?),
            ),
            CanonicalTerm::Imp(a, b) => CanonicalTerm::Imp(
                Arc::new(walk(a, target_s1, d, mask, cursor, changed)?),
                Arc::new(walk(b, target_s1, d, mask, cursor, changed)?),
            ),
            CanonicalTerm::Eq(ty, a, b) => CanonicalTerm::Eq(
                ty.clone(),
                Arc::new(walk(a, target_s1, d, mask, cursor, changed)?),
                Arc::new(walk(b, target_s1, d, mask, cursor, changed)?),
            ),
            CanonicalTerm::Lam(ty, b) => CanonicalTerm::Lam(
                ty.clone(),
                Arc::new(walk(b, target_s1, d + 1, mask, cursor, changed)?),
            ),
            CanonicalTerm::Forall(ty, b) => CanonicalTerm::Forall(
                ty.clone(),
                Arc::new(walk(b, target_s1, d + 1, mask, cursor, changed)?),
            ),
            CanonicalTerm::Exists(ty, b) => CanonicalTerm::Exists(
                ty.clone(),
                Arc::new(walk(b, target_s1, d + 1, mask, cursor, changed)?),
            ),
            _ => node.clone(),
        })
    }
    let out = walk(&goal_s1, &target_s1, 0, mask, &mut cursor, &mut changed)?;
    (changed && cursor == mask.len()).then_some(out)
}

/// Build `λz:Set. ∀y_1..y_r:Set. (H_1 => ... => H_q => goal)[target@mask := z, g_j := y_j]`.
/// When `gen_terms` begins with `target`, every remaining (passive) occurrence of `target`
/// in `goal` and in `guard_terms` is universally generalized as `∀y_1:Set`.
fn build_masked_generalized_pred<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    mask: &[bool],
    gen_terms: &[CanonicalTerm<G>],
    guard_terms: &[CanonicalTerm<G>],
) -> Option<CanonicalTerm<G>> {
    let mut cur = replace_target_occurrences_s1(goal, target, mask)?;
    for h in guard_terms.iter().rev() {
        let h_s1 = felix_core::shift_canonical(1, 0, h);
        cur = CanonicalTerm::Imp(Arc::new(h_s1), Arc::new(cur));
    }
    for (k, g_term) in gen_terms.iter().enumerate() {
        let shifted = felix_core::shift_canonical(k + 1, 0, g_term);
        cur = build_leibniz_pred(&cur, &shifted)?;
    }
    for _ in 0..gen_terms.len() {
        cur = CanonicalTerm::Forall(CoreType::Set, Arc::new(cur));
    }
    let lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(cur));
    if term_size_bounded(&lam, MAX_PRED_SIZE + 1) <= MAX_PRED_SIZE && ctx.scoped_term(&lam).is_ok()
    {
        Some(lam)
    } else {
        None
    }
}

/// Build `λx:Set. ∀y_1:Set. ... ∀y_r:Set. (H_1 => ... => H_q => goal)[target := x, g_j := y_j]`.
pub(in crate::engines) fn build_generalized_pred<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    gen_terms: &[CanonicalTerm<G>],
    guard_terms: &[CanonicalTerm<G>],
) -> Option<CanonicalTerm<G>> {
    let mut body = goal.clone();
    for h in guard_terms.iter().rev() {
        body = CanonicalTerm::Imp(Arc::new(h.clone()), Arc::new(body));
    }
    let mut cur = build_leibniz_pred(&body, target)?;
    for (k, g_term) in gen_terms.iter().enumerate() {
        let shifted = felix_core::shift_canonical(k + 1, 0, g_term);
        cur = build_leibniz_pred(&cur, &shifted)?;
    }
    for _ in 0..gen_terms.len() {
        cur = CanonicalTerm::Forall(CoreType::Set, Arc::new(cur));
    }
    let lam = CanonicalTerm::Lam(CoreType::Set, Arc::new(cur));
    if term_size_bounded(&lam, MAX_PRED_SIZE + 1) <= MAX_PRED_SIZE && ctx.scoped_term(&lam).is_ok()
    {
        Some(lam)
    } else {
        None
    }
}

/// Returns `true` iff `needle` (living at depth 0) occurs strictly inside a `Lam` body in `root`.
/// Generalizing a `Global` constant captured inside a `Lam` (e.g. `map(λ_. v_x__, ...)`) turns
/// a closed lambda into an open lambda with a free binder, breaking closed HO instantiation.
fn occurs_under_lam<G: Clone + Eq>(root: &CanonicalTerm<G>, needle: &CanonicalTerm<G>) -> bool {
    let mut found = false;
    fn go<G: Clone + Eq>(
        node: &CanonicalTerm<G>,
        needle: &CanonicalTerm<G>,
        d: usize,
        in_lam: bool,
        visits: &mut usize,
        found: &mut bool,
    ) {
        if *found || *visits >= 256 {
            return;
        }
        *visits += 1;
        if in_lam {
            if let Some(unsh) = unshift_canonical(node, d, 0) {
                if &unsh == needle {
                    *found = true;
                    return;
                }
            }
        }
        match node {
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                go(a, needle, d, in_lam, visits, found);
                go(b, needle, d, in_lam, visits, found);
            }
            CanonicalTerm::Not(a) => go(a, needle, d, in_lam, visits, found),
            CanonicalTerm::Lam(_, a) => go(a, needle, d + 1, true, visits, found),
            CanonicalTerm::Forall(_, a) | CanonicalTerm::Exists(_, a) => {
                go(a, needle, d + 1, in_lam, visits, found)
            }
            _ => {}
        }
    }
    let mut visits = 0usize;
    go(root, needle, 0, false, &mut visits, &mut found);
    found
}

/// Count unshared tree occurrences of `sub` at depth 0 inside `root` (bounded walk).
fn count_subterm_occurrences<G: Clone + PartialEq>(
    root: &CanonicalTerm<G>,
    sub: &CanonicalTerm<G>,
) -> usize {
    let mut count = 0usize;
    let mut visits = 0usize;
    let mut stack = vec![(root, 0usize)];
    while let Some((node, d)) = stack.pop() {
        visits += 1;
        if visits > 256 {
            break;
        }
        if let Some(unsh) = unshift_canonical(node, d, 0) {
            if &unsh == sub {
                count += 1;
                if count >= 2 {
                    break;
                }
                continue;
            }
        }
        match node {
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((b, d));
                stack.push((a, d));
            }
            CanonicalTerm::Not(a) => stack.push((a, d)),
            CanonicalTerm::Lam(_, a)
            | CanonicalTerm::Forall(_, a)
            | CanonicalTerm::Exists(_, a) => stack.push((a, d + 1)),
            _ => {}
        }
    }
    count
}

impl<G: Clone + Ord> Reduction<G> {
    /// Collect applicable structural (1-ary) and relational (2-ary) induction schemas once
    /// (caching whether `problem.premises` contains any schema on `search.has_premise_ind_schema`
    /// so non-inductive problems scan premises at most once across all rounds and recursive calls!).
    pub(super) fn collect_induction_schemas(
        &self,
        problem: &SolverProblem<'_, G>,
        search: &mut Search<'_, '_, G>,
    ) -> Vec<CollectedSchema<G>> {
        if matches!(
            self.work_goal.term(),
            CanonicalTerm::Truth
                | CanonicalTerm::Forall(_, _)
                | CanonicalTerm::Imp(_, _)
                | CanonicalTerm::Not(_)
        ) || self.known_hyps.contains(self.work_goal.term())
            || term_size_bounded(self.work_goal.term(), 161) > 160
        {
            return Vec::new();
        }
        let taut_flags = search.tautology_premises.as_deref().unwrap_or(&[]);
        collect_schemas(
            &self.work_ctx,
            problem.premises,
            taut_flags,
            search.has_premise_ind_schema,
            search.budget,
        )
    }

    /// Attempt 0-TCB backward goal-directed structural & 2-ary relational induction on
    /// `self.work_goal` in `self.work_ctx` using pre-collected `schemas`. Proves Base branches
    /// fail-fast before Step branches and allows nested induction up to `MAX_IND_DEPTH`.
    pub(super) fn try_backward_induction_with_schemas(
        &self,
        problem: &SolverProblem<'_, G>,
        schemas: &[CollectedSchema<G>],
        depth: Depth,
        cap: usize,
        search: &mut Search<'_, '_, G>,
    ) -> Result<Option<BuiltProof<G>>, IncompleteReason> {
        let min_cap = if depth.ind > 0 { 1_536 } else { 3_072 };
        if !search.budget.is_tier2() || depth.ind >= MAX_IND_DEPTH || cap < min_cap || schemas.is_empty() {
            return Ok(None);
        }

        let unary_schemas: Vec<&InductionSchema<G>> = schemas
            .iter()
            .filter_map(|s| match s {
                CollectedSchema::Unary(u) => Some(u),
                CollectedSchema::Binary(_) => None,
            })
            .collect();
        let binary_schemas: Vec<&BinaryRelIndSchema<G>> = schemas
            .iter()
            .filter_map(|s| match s {
                CollectedSchema::Binary(b) => Some(b),
                CollectedSchema::Unary(_) => None,
            })
            .collect();

        // Try 2-ary relational induction (direct + pair-exhaustion bridge) at `depth.ind == 0`
        // whenever binary relational schemas are present (e.g. `trancl_induct`, `Permutation_ind`).
        if !binary_schemas.is_empty() && depth.ind == 0 {
            let bin_cap = if unary_schemas.is_empty() {
                cap
            } else {
                crate::engines::percent(cap, 45).max(min_cap).min(cap)
            };
            if let Some(pf) = self.try_binary_relational_induction(
                problem,
                &binary_schemas,
                depth,
                bin_cap,
                search,
            )? {
                return Ok(Some(pf));
            }
            if unary_schemas.is_empty() || search.remaining() < min_cap {
                return Ok(None);
            }
        }
        if unary_schemas.is_empty() {
            return Ok(None);
        }

        let candidates = {
            let taut_flags = search.tautology_premises.as_deref().unwrap_or(&[]);
            self.synthesize_induction_candidates(
                problem,
                taut_flags,
                &unary_schemas,
                depth,
                search.budget,
            )
        };
        if candidates.is_empty() {
            return Ok(None);
        }

        let max_cands = if depth.ind == 0 {
            if search.budget.is_tier3() { 6 } else { 4 }
        } else {
            2
        };
        let to_try: Vec<IndCandidate<G>> = candidates.into_iter().take(max_cands).collect();
        let total = to_try.len();

        let unary_cap = cap.min(search.remaining());
        if unary_cap < min_cap {
            return Ok(None);
        }
        search.alternative(unary_cap, |branch| {
            let mut last_err = IncompleteReason::Saturated;
            for (idx, cand) in to_try.into_iter().enumerate() {
                branch.ready()?;
                let left = total - idx;
                let share = if left == 1 {
                    branch.remaining()
                } else if idx == 0 {
                    // Front-load #1 recursive-position-ranked candidate; unused work is refunded
                    // in full on fast Base failure!
                    let first_pct = if depth.ind > 0 { 70 } else { 60 };
                    crate::engines::percent(branch.remaining(), first_pct)
                        .max(1_536)
                        .min(branch.remaining())
                } else {
                    (branch.remaining() / left)
                        .max(1_536)
                        .min(branch.remaining())
                };
                match branch.attempt(share, |s| {
                    prove_with_candidate(
                        problem,
                        &self.work_ctx,
                        &self.work_goal,
                        unary_schemas[cand.schema_idx],
                        &cand,
                        depth,
                        s,
                    )
                }) {
                    Ok(pf) => return Ok(pf),
                    Err(e) if e.is_rejected() => return Err(e),
                    Err(e) => last_err = e,
                }
            }
            Err(last_err)
        })
    }

    fn try_binary_relational_induction(
        &self,
        problem: &SolverProblem<'_, G>,
        binary_schemas: &[&BinaryRelIndSchema<G>],
        depth: Depth,
        cap: usize,
        search: &mut Search<'_, '_, G>,
    ) -> Result<Option<BuiltProof<G>>, IncompleteReason> {
        let cap = cap.min(search.remaining());
        if cap < 3_072 {
            return Ok(None);
        }
        let taut_flags = search.tautology_premises.as_deref().unwrap_or(&[]);
        let direct_cands = synthesize_binary_candidates_in_ctx(
            &self.work_ctx,
            self.work_goal.term(),
            &self.derived_instances,
            problem,
            taut_flags,
            binary_schemas,
            &[],
            search.budget,
        );
        if !direct_cands.is_empty() {
            let to_try: Vec<BinaryIndCandidate<G>> = direct_cands.into_iter().take(3).collect();
            let total = to_try.len();
            let found = search.alternative(cap, |branch| {
                let mut last_err = IncompleteReason::Saturated;
                for (idx, cand) in to_try.into_iter().enumerate() {
                    branch.ready()?;
                    let left = total - idx;
                    let share = if left == 1 {
                        branch.remaining()
                    } else {
                        (branch.remaining() / left)
                            .max(1_536)
                            .min(branch.remaining())
                    };
                    match branch.attempt(share, |s| {
                        prove_with_binary_candidate(
                            problem,
                            &self.work_ctx,
                            &self.work_goal,
                            binary_schemas[cand.schema_idx],
                            &cand,
                            depth,
                            s,
                        )
                    }) {
                        Ok(pf) => return Ok(pf),
                        Err(e) if e.is_rejected() => return Err(e),
                        Err(e) => last_err = e,
                    }
                }
                Err(last_err)
            })?;
            if found.is_some() {
                return Ok(found);
            }
        }
        // Pair-exhaustion bridge: when a binary schema's `TargetGuard` matches `ctor @ x1 @ x2`
        // (e.g. `member(Pair(x1, x2), trancl(r))`) and a premise is a matching 2-variable
        // exhaustion axiom, open `p = ctor(a, b)` via 0-TCB classical exhaustion and re-match!
        let rem_cap = cap.min(search.remaining());
        if rem_cap < 3_072 || matches!(self.work_goal.term(), CanonicalTerm::Falsum) {
            return Ok(None);
        }
        let mut credit = 0usize;
        let taut_flags = search.tautology_premises.as_deref().unwrap_or(&[]);
        let mut bridges: Vec<(usize, PairExhaustionAxiom<G>, Option<G>, CanonicalTerm<G>, Option<FactRef>)> =
            Vec::new();
        let mut goal_sets = BTreeSet::new();
        collect_small_set_terms(&self.work_ctx, self.work_goal.term(), 0, &mut goal_sets);
        let p_cands: Vec<CanonicalTerm<G>> = goal_sets
            .into_iter()
            .filter(|t| matches!(t, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)))
            .take(6)
            .collect();
        if p_cands.is_empty() {
            return Ok(None);
        }
        let lookup = GuardLookup::build(
            &self.work_ctx,
            problem.premises,
            taut_flags,
            search.budget,
            &mut credit,
        );
        for (s_idx, schema) in binary_schemas.iter().enumerate() {
            let Some((ctor, outer_head)) = binary_schema_pair_ctor(schema) else {
                continue;
            };
            let Some(exh) = find_pair_exhaustion_axiom(
                &self.work_ctx,
                problem.premises,
                taut_flags,
                &ctor,
                search.budget,
                &mut credit,
            ) else {
                continue;
            };
            for p_term in &p_cands {
                if bridges.len() >= 2 {
                    break;
                }
                let y_guard_ref = if let Some(ref yg_tmpl) = exh.y_guard {
                    let Some(yg_t) = substitute_outer_slots(yg_tmpl, 1, &[Some(p_term)]) else {
                        continue;
                    };
                    let Some(r) = lookup.find(&self.work_ctx, &yg_t) else {
                        continue;
                    };
                    Some(r)
                } else {
                    None
                };
                // Verify at least one fact matching `outer_head` mentions `p_term` so we only
                // open pair exhaustion when a relational guard can actually fire.
                let has_rel_fact = lookup.iter_facts().take(256).any(|fact| {
                    let head_ok = outer_head.as_ref().is_none_or(|oh| {
                        matches!(fact.application_spine().0, CanonicalTerm::Global(g) if g == oh)
                    });
                    head_ok && contains_term(fact, p_term, 0)
                });
                if !has_rel_fact {
                    continue;
                }
                bridges.push((
                    s_idx,
                    PairExhaustionAxiom {
                        source: exh.source,
                        ctor_head: exh.ctor_head.clone(),
                        y_guard: exh.y_guard.clone(),
                        a_guard: exh.a_guard.clone(),
                        b_guard: exh.b_guard.clone(),
                        eq_flipped: exh.eq_flipped,
                    },
                    outer_head.clone(),
                    p_term.clone(),
                    y_guard_ref,
                ));
            }
        }
        if bridges.is_empty() {
            return Ok(None);
        }
        let total = bridges.len();
        search.alternative(rem_cap, |branch| {
            let mut last_err = IncompleteReason::Saturated;
            for (idx, (s_idx, exh, outer_head, p_term, y_guard_ref)) in
                bridges.into_iter().enumerate()
            {
                branch.ready()?;
                let left = total - idx;
                let share = (branch.remaining() / left)
                    .max(1_536)
                    .min(branch.remaining());
                match branch.attempt(share, |s| {
                    prove_with_pair_exhaustion_bridge(
                        problem,
                        &self.work_ctx,
                        &self.work_goal,
                        &self.derived_instances,
                        binary_schemas[s_idx],
                        &exh,
                        outer_head.as_ref(),
                        &p_term,
                        y_guard_ref,
                        depth,
                        s,
                    )
                }) {
                    Ok(pf) => return Ok(pf),
                    Err(e) if e.is_rejected() => return Err(e),
                    Err(e) => last_err = e,
                }
            }
            Err(last_err)
        })
    }

    fn synthesize_induction_candidates(
        &self,
        problem: &SolverProblem<'_, G>,
        taut_flags: &[bool],
        schemas: &[&InductionSchema<G>],
        depth: Depth,
        budget: &mut BudgetTracker,
    ) -> Vec<IndCandidate<G>> {
        let ctx = &self.work_ctx;
        let goal_t = self.work_goal.term();
        let mut credit = 0usize;

        // Identify ambient `Set` binders & `Global`s occurring in any non-derived quantified
        // local hypothesis (such as an outer induction hypothesis `IH` during nested induction!).
        // Those symbols are fixed by the outer induction and should NOT be universally
        // generalized (and are skipped as inner induction targets).
        let mut fixed_by_quant_hyp: BTreeSet<usize> = BTreeSet::new();
        let mut fixed_globals_by_quant_hyp: BTreeSet<G> = BTreeSet::new();
        if depth.ind > 0 {
            for h in ctx.hypotheses() {
                let ht = h.term();
                if self.derived_instances.contains(ht) || is_quantifier_free(ht) {
                    continue;
                }
                for (bi, ty) in crate::engines::patterns::outer_bindings(ctx.types()) {
                    if *ty == CoreType::Set && has_free_bound(ht, bi) {
                        fixed_by_quant_hyp.insert(bi);
                    }
                }
                let mut visits = 0usize;
                crate::dag::any([ht], |n| {
                    visits += 1;
                    if visits > 256 {
                        return true;
                    }
                    if let CanonicalTerm::Global(g) = n {
                        fixed_globals_by_quant_hyp.insert(g.clone());
                    }
                    false
                });
            }
        }

        // Collect compact local hypotheses (excluding `derived_instances` and `work_goal`) that
        // can be folded into induction predicates as guards/assumptions. At `depth.ind == 0`,
        // also allow compact FO-quantified conjecture hypotheses (e.g. `∀k. in_int(a, n, k) => ...`)
        // that depend on the induction target!
        let mut local_qf_hyps: Vec<(FactRef, CanonicalTerm<G>, bool)> = Vec::new();
        for (ix, h) in ctx.hypotheses().iter().enumerate() {
            if !budget.prepay(1, &mut credit) {
                break;
            }
            let ht = h.term();
            let qf_ok = is_quantifier_free(ht)
                || (depth.ind == 0
                    && !crate::dag::any([ht], |n| {
                        matches!(n, CanonicalTerm::Lam(..))
                            || matches!(
                                n,
                                CanonicalTerm::Forall(ty, _) | CanonicalTerm::Exists(ty, _)
                                    if *ty != CoreType::Set
                            )
                    }));
            if ht == goal_t
                || self.derived_instances.contains(ht)
                || term_size_bounded(ht, MAX_GUARD_SIZE + 1) > MAX_GUARD_SIZE
                || !qf_ok
            {
                continue;
            }
            let is_sort = is_unary_sort_guard(ht).is_some();
            local_qf_hyps.push((hyp_ref(ctx, ix), ht.clone(), is_sort));
        }

        // Collect `Set` subterms from `work_goal` (or from the newest non-sort QF hypothesis,
        // falling back to the newest QF hypothesis for unary negated conjectures `∀n. ¬P(n)`!).
        let mut set_terms: BTreeSet<CanonicalTerm<G>> = BTreeSet::new();
        let mut falsum_seed_hyp: Option<(FactRef, CanonicalTerm<G>)> = None;
        if matches!(goal_t, CanonicalTerm::Falsum) {
            if let Some((fref, ht, _)) = local_qf_hyps
                .iter()
                .find(|(_, _, is_sort)| !*is_sort)
                .or_else(|| local_qf_hyps.first())
            {
                collect_small_set_terms(ctx, ht, 0, &mut set_terms);
                falsum_seed_hyp = Some((*fref, ht.clone()));
            }
        } else {
            collect_small_set_terms(ctx, goal_t, 0, &mut set_terms);
        }

        let mut bound_sets: Vec<usize> = set_terms
            .iter()
            .filter_map(|t| match t {
                CanonicalTerm::Bound(bi) => Some(*bi),
                _ => None,
            })
            .collect();
        // Order ambient binders: non-IH-fixed FIRST, then outermost-first (descending De Bruijn
        // index, matching `∀m n p.` left-to-right order!).
        bound_sets.sort_unstable_by_key(|&bi| {
            (fixed_by_quant_hyp.contains(&bi), std::cmp::Reverse(bi))
        });
        bound_sets.truncate(6);

        let global_sets: Vec<CanonicalTerm<G>> = set_terms
            .iter()
            .filter(|t| matches!(t, CanonicalTerm::Global(_)))
            .take(4)
            .cloned()
            .collect();

        // Collect compact quantifier-free non-tautology premises mentioning any `global_sets`
        // (for Isabelle Skolemized conjectures like `conj_0: v_n__ <= v_m__` or `v_A__ <= v_B__`).
        let mut prem_qf_guards: Vec<(FactRef, CanonicalTerm<G>, bool)> = Vec::new();
        if !global_sets.is_empty() && problem.premises.len() <= 256 {
            for (ix, p) in problem.premises.iter().enumerate() {
                if prem_qf_guards.len() >= 12 || !budget.prepay(1, &mut credit) {
                    break;
                }
                if taut_flags.get(ix).copied().unwrap_or(false) {
                    continue;
                }
                let pt = p.fact.term();
                if pt == goal_t
                    || term_size_bounded(pt, MAX_GUARD_SIZE + 1) > MAX_GUARD_SIZE
                    || !is_quantifier_free(pt)
                {
                    continue;
                }
                if global_sets.iter().any(|g| contains_term(pt, g, 0)) {
                    let is_sort = is_unary_sort_guard(pt).is_some();
                    prem_qf_guards.push((FactRef::Premise(ix), pt.clone(), is_sort));
                }
            }
        }

        // Build metered O(log N) lookup table for compact target guards across hypotheses and
        // closed non-tautology premises (avoids O(|schemas| × |targets| × |premises|) rescans).
        let guard_lookup = GuardLookup::build(ctx, problem.premises, taut_flags, budget, &mut credit);

        let mut out: Vec<IndCandidate<G>> = Vec::new();
        let mut seen_keys: BTreeSet<(usize, Vec<CanonicalTerm<G>>, CanonicalTerm<G>, CanonicalTerm<G>)> =
            BTreeSet::new();

        // Optional neural `SynthesisTask::InductionPred` suggestions (strictly zero overhead
        // when unguided: gated on `#[cfg(feature = "guidance")]` + `crate::guidance::synthesizes()`).
        #[cfg(feature = "guidance")]
        let mut advised_lams: Vec<CanonicalTerm<G>> = Vec::new();
        #[cfg(feature = "guidance")]
        if crate::guidance::synthesizes() && depth.ind == 0 {
            let set_to_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
            let tier = if budget.is_tier3() { 3 } else { 2 };
            let max_p = crate::guidance::MAX_SYNTH_PREMISES;
            let prem_refs: Vec<&CanonicalTerm<G>> = problem
                .premises
                .iter()
                .enumerate()
                .filter(|(ix, _)| !taut_flags.get(*ix).copied().unwrap_or(false))
                .take(max_p)
                .map(|(_, p)| p.fact.term())
                .collect();
            let prem_trunc = problem.premises.len() > prem_refs.len();
            let verified = crate::guidance::suggest_terms(
                crate::guidance::SynthesisTask::InductionPred,
                tier,
                ctx,
                &self.work_goal,
                &prem_refs,
                problem.premises.len(),
                prem_trunc,
                &set_to_prop,
            );
            for (rank, lam_sc) in verified.into_iter().take(4).enumerate() {
                let lam = lam_sc.term().clone();
                advised_lams.push(lam.clone());
                for (s_idx, schema) in schemas.iter().enumerate() {
                    for target in bound_sets
                        .iter()
                        .map(|&bi| CanonicalTerm::Bound(bi))
                        .chain(global_sets.iter().cloned())
                    {
                        for mg in match_schema_guards(ctx, &guard_lookup, schema, &target, budget, &mut credit) {
                            let app =
                                CanonicalTerm::App(Arc::new(lam.clone()), Arc::new(target.clone()));
                            let Some(norm) = beta_norm_checked(&app, budget) else {
                                continue;
                            };
                            if &norm == goal_t
                                && seen_keys.insert((
                                    s_idx,
                                    mg.param_vals.clone(),
                                    target.clone(),
                                    lam.clone(),
                                ))
                            {
                                out.push(IndCandidate {
                                    schema_idx: s_idx,
                                    param_vals: mg.param_vals,
                                    param_guard_refs: mg.param_guard_refs,
                                    target: target.clone(),
                                    target_guard_refs: mg.target_guard_refs,
                                    pred_lam: lam.clone(),
                                    gen_terms: Vec::new(),
                                    hyp_guard_refs: Vec::new(),
                                    priority: (0, rank, 0),
                                });
                            }
                        }
                    }
                }
            }
        }

        // Helper to push a deduplicated candidate (supports both full-occurrence and
        // masked active/subset `indgen` abstraction).
        let mut push_cand_masked = |s_idx: usize,
                                    param_vals: Vec<CanonicalTerm<G>>,
                                    param_guard_refs: Vec<FactRef>,
                                    target: CanonicalTerm<G>,
                                    target_guard_refs: Vec<FactRef>,
                                    target_guard_terms: &[CanonicalTerm<G>],
                                    gen_terms: Vec<CanonicalTerm<G>>,
                                    guard_pool: &[(FactRef, CanonicalTerm<G>, bool)],
                                    required_guard: Option<(FactRef, &CanonicalTerm<G>)>,
                                    mask: Option<&[bool]>,
                                    include_target_guards_for_passive: bool,
                                    priority: (u8, usize, usize)| {
            // Select compact guards mentioning `target` or any `gen_terms` (always include
            // sort guards for `gen_terms`, exclude `schema`'s own `target_guard_terms` unless
            // universalizing passive occurrences of `target`, cap 8).
            let mut hyp_guard_refs: Vec<FactRef> = Vec::new();
            let mut hyp_guard_terms: Vec<CanonicalTerm<G>> = Vec::new();
            let mut non_sort_cnt = 0usize;

            if include_target_guards_for_passive {
                for (tref, tterm) in target_guard_refs.iter().zip(target_guard_terms.iter()) {
                    if hyp_guard_terms.len() < 8 && !hyp_guard_terms.contains(tterm) {
                        hyp_guard_refs.push(*tref);
                        hyp_guard_terms.push(tterm.clone());
                    }
                }
            }
            if let Some((fref, ref ht)) = falsum_seed_hyp {
                if !target_guard_terms.contains(ht) {
                    hyp_guard_refs.push(fref);
                    hyp_guard_terms.push(ht.clone());
                    non_sort_cnt += 1;
                }
            }
            if let Some((req_ref, req_t)) = required_guard {
                if !target_guard_terms.contains(req_t) && !hyp_guard_terms.contains(req_t) {
                    hyp_guard_refs.push(req_ref);
                    hyp_guard_terms.push(req_t.clone());
                    non_sort_cnt += 1;
                }
            }

            // First pass: sort guards for generalized terms `gen_terms`.
            for (fref, ht, is_sort) in guard_pool {
                if !*is_sort || hyp_guard_terms.len() >= 8 {
                    continue;
                }
                if (!include_target_guards_for_passive && target_guard_terms.contains(ht))
                    || hyp_guard_terms.contains(ht)
                {
                    continue;
                }
                if let Some(arg) = is_unary_sort_guard(ht) {
                    if gen_terms.contains(arg) {
                        hyp_guard_refs.push(*fref);
                        hyp_guard_terms.push(ht.clone());
                    }
                }
            }
            // Second pass: non-sort relational/arithmetic assumptions mentioning `target` or `gen_terms`.
            for (fref, ht, is_sort) in guard_pool {
                if *is_sort || non_sort_cnt >= 4 || hyp_guard_terms.len() >= 8 {
                    continue;
                }
                if (!include_target_guards_for_passive && target_guard_terms.contains(ht))
                    || hyp_guard_terms.contains(ht)
                {
                    continue;
                }
                if contains_term(ht, &target, 0)
                    || gen_terms.iter().any(|gt| contains_term(ht, gt, 0))
                {
                    hyp_guard_refs.push(*fref);
                    hyp_guard_terms.push(ht.clone());
                    non_sort_cnt += 1;
                }
            }

            let pred_opt = match mask {
                Some(m) => build_masked_generalized_pred(
                    ctx,
                    goal_t,
                    &target,
                    m,
                    &gen_terms,
                    &hyp_guard_terms,
                ),
                None => build_generalized_pred(ctx, goal_t, &target, &gen_terms, &hyp_guard_terms),
            };
            if let Some(pred_lam) = pred_opt {
                if seen_keys.insert((s_idx, param_vals.clone(), target.clone(), pred_lam.clone())) {
                    #[cfg(feature = "guidance")]
                    let priority = if let Some(rank) =
                        advised_lams.iter().position(|a| a == &pred_lam)
                    {
                        (0, rank, 0)
                    } else {
                        priority
                    };
                    out.push(IndCandidate {
                        schema_idx: s_idx,
                        param_vals,
                        param_guard_refs,
                        target,
                        target_guard_refs,
                        pred_lam,
                        gen_terms,
                        hyp_guard_refs,
                        priority,
                    });
                }
            }
        };
        let allow_indgen = depth.ind == 0
            && !matches!(goal_t, CanonicalTerm::Falsum)
            && term_size_bounded(goal_t, 128) <= 128;

        // Precompute constructor-guided active recursive positions per schema so variables
        // sitting directly in constructor-eliminating argument positions (e.g. `add(x, y)` arg 0,
        // `dist(x, y)` args 0/1) are ALWAYS prioritized ahead of passive variables!
        let rec_positions_by_schema: Vec<BTreeSet<(G, usize)>> = schemas
            .iter()
            .map(|s| collect_recursive_positions(ctx, problem.premises, taut_flags, s, budget))
            .collect();
        let score_root = falsum_seed_hyp
            .as_ref()
            .map_or(goal_t, |(_, ht)| ht);

        // 1. Ambient `Set` binder targets (Coq / HOL4 / TPTP universal goals & nested Step subgoals).
        for (s_idx, schema) in schemas.iter().enumerate() {
            let rec_pos = &rec_positions_by_schema[s_idx];
            let strong_pen = u8::from(schema.is_strong);
            for (rank, &bi) in bound_sets.iter().enumerate() {
                if !budget.prepay(1, &mut credit) {
                    break;
                }
                if depth.ind > 0 && fixed_by_quant_hyp.contains(&bi) {
                    continue;
                }
                let target = CanonicalTerm::Bound(bi);
                let matched = match_schema_guards(ctx, &guard_lookup, schema, &target, budget, &mut credit);
                if matched.is_empty() {
                    continue;
                }
                let rec_score = score_target_recursive_positions(score_root, &target, rec_pos);
                // Invert score into ascending priority key (capped at 64 so smaller = higher score).
                let inv_score = 64usize.saturating_sub(rec_score.min(64));
                // Generalized ambient binders: all OTHER goal `Set` binders NOT fixed by an outer
                // quantified hyp (`IH`), up to `MAX_GEN_BINDERS` (5).
                let gen_terms: Vec<CanonicalTerm<G>> = bound_sets
                    .iter()
                    .copied()
                    .filter(|&bj| bj != bi && !fixed_by_quant_hyp.contains(&bj))
                    .take(MAX_GEN_BINDERS)
                    .map(CanonicalTerm::Bound)
                    .collect();
                let occ_active = if allow_indgen {
                    classify_target_occurrences(goal_t, &target, rec_pos)
                        .filter(|v| (2..=4).contains(&v.len()))
                } else {
                    None
                };
                for mg in matched {
                    // Prefer parameterized inductive-predicate induction (e.g. `Sorted_ind`
                    // matching `Sorted(R, l)`) ahead of plain structural list induction!
                    let param_boost = !schema.param_tys.is_empty() && !schema.is_strong;
                    let gen_tier = if param_boost { 1 } else { 1 + strong_pen };
                    let score_key = if param_boost { 0 } else { inv_score };
                    if !gen_terms.is_empty() {
                        push_cand_masked(
                            s_idx,
                            mg.param_vals.clone(),
                            mg.param_guard_refs.clone(),
                            target.clone(),
                            mg.target_guard_refs.clone(),
                            &mg.target_guard_terms,
                            gen_terms.clone(),
                            &local_qf_hyps,
                            None,
                            None,
                            false,
                            (gen_tier, score_key, rank),
                        );
                    }
                    let direct_tier = if bound_sets.len() <= 1 {
                        gen_tier
                    } else {
                        3 + strong_pen
                    };
                    push_cand_masked(
                        s_idx,
                        mg.param_vals.clone(),
                        mg.param_guard_refs.clone(),
                        target.clone(),
                        mg.target_guard_refs.clone(),
                        &mg.target_guard_terms,
                        Vec::new(),
                        &local_qf_hyps,
                        None,
                        None,
                        false,
                        (direct_tier, score_key, rank),
                    );
                    // Vampire-style active-occurrence & subset-of-occurrences subterm
                    // generalization (`indgen`), strictly ranked below standard all-occurrence
                    // induction so existing proofs incur zero overhead.
                    if let Some(ref active_mask) = occ_active {
                        let has_active = active_mask.iter().any(|&a| a);
                        let has_passive = active_mask.iter().any(|&a| !a);
                        let mut passive_gen = Vec::with_capacity(
                            (1 + gen_terms.len()).min(MAX_GEN_BINDERS),
                        );
                        passive_gen.push(target.clone());
                        passive_gen.extend(
                            gen_terms.iter().take(MAX_GEN_BINDERS - 1).cloned(),
                        );
                        if has_active && has_passive {
                            // 1. Active-only + universalized passive: `λz. ∀y. Φ(z_active, y_passive)`
                            push_cand_masked(
                                s_idx,
                                mg.param_vals.clone(),
                                mg.param_guard_refs.clone(),
                                target.clone(),
                                mg.target_guard_refs.clone(),
                                &mg.target_guard_terms,
                                passive_gen,
                                &local_qf_hyps,
                                None,
                                Some(active_mask),
                                true,
                                (4 + strong_pen, score_key, rank.saturating_mul(2)),
                            );
                            // 2. Active-only fixed passive: `λz. Φ(z_active, target_passive)`
                            push_cand_masked(
                                s_idx,
                                mg.param_vals,
                                mg.param_guard_refs,
                                target.clone(),
                                mg.target_guard_refs,
                                &mg.target_guard_terms,
                                gen_terms.clone(),
                                &local_qf_hyps,
                                None,
                                Some(active_mask),
                                false,
                                (4 + strong_pen, score_key, rank.saturating_mul(2) + 1),
                            );
                        } else {
                            // 3. ContextSubsetReplacement: up to 2 single-occurrence abstractions
                            for occ_i in 0..active_mask.len().min(2) {
                                let mut sub_mask = vec![false; active_mask.len()];
                                sub_mask[occ_i] = true;
                                push_cand_masked(
                                    s_idx,
                                    mg.param_vals.clone(),
                                    mg.param_guard_refs.clone(),
                                    target.clone(),
                                    mg.target_guard_refs.clone(),
                                    &mg.target_guard_terms,
                                    passive_gen.clone(),
                                    &local_qf_hyps,
                                    None,
                                    Some(&sub_mask),
                                    true,
                                    (5 + strong_pen, score_key, rank.saturating_mul(2) + occ_i),
                                );
                            }
                        }
                    }
                }
            }
        }

        // Collect all constructor heads across all collected schemas so 0-ary constructors
        // (`O`, `Nil`, `One`) are never mistakenly generalized as Skolem constants or single-
        // occurrence compound induction subterms.
        let mut all_ctor_heads: BTreeSet<G> = BTreeSet::new();
        for s in schemas {
            for ch in &s.ctor_heads {
                all_ctor_heads.insert(ch.clone());
            }
        }

        // 2. Ground `Global` `Set` targets (Isabelle/AFP Skolemized goals `v_xs__`, `v_n__`).
        let mut combined_guards = local_qf_hyps.clone();
        combined_guards.extend(prem_qf_guards.iter().cloned());
        if !global_sets.is_empty() {
            // Count how many non-tautology premises mention each goal `Global` (bounded scan,
            // stopping at 4) so only genuine Skolemized conjecture constants (`<= 3` premises,
            // non-constructor, with a unary sort guard) are generalized as companion `gen_terms`.
            let mut global_prem_occs: BTreeMap<G, usize> = BTreeMap::new();
            let mut global_has_sort_guard: BTreeSet<G> = BTreeSet::new();
            for (_, ht, is_sort) in &combined_guards {
                if *is_sort {
                    if let Some(CanonicalTerm::Global(g)) = is_unary_sort_guard(ht) {
                        global_has_sort_guard.insert(g.clone());
                    }
                }
            }
            if problem.premises.len() <= 512 {
                let cand_globals: Vec<G> = global_sets
                    .iter()
                    .filter_map(|t| match t {
                        CanonicalTerm::Global(g)
                            if !all_ctor_heads.contains(g)
                                && global_has_sort_guard.contains(g) =>
                        {
                            Some(g.clone())
                        }
                        _ => None,
                    })
                    .collect();
                if !cand_globals.is_empty() {
                    for (ix, p) in problem.premises.iter().enumerate() {
                        if !budget.prepay(1, &mut credit) {
                            break;
                        }
                        if taut_flags.get(ix).copied().unwrap_or(false) {
                            continue;
                        }
                        let pt = p.fact.term();
                        for g in &cand_globals {
                            let entry = global_prem_occs.entry(g.clone()).or_insert(0);
                            if *entry >= 4 {
                                continue;
                            }
                            let mut visits = 0usize;
                            let mut hit = false;
                            crate::dag::any([pt], |n| {
                                if matches!(n, CanonicalTerm::Global(x) if x == g) {
                                    hit = true;
                                    return true;
                                }
                                visits += 1;
                                visits >= 256
                            });
                            if hit {
                                *entry += 1;
                            }
                        }
                    }
                }
            }

            for (s_idx, schema) in schemas.iter().enumerate() {
                let rec_pos = &rec_positions_by_schema[s_idx];
                let strong_pen = u8::from(schema.is_strong);
                for (rank, target) in global_sets.iter().enumerate() {
                    if !budget.prepay(1, &mut credit) {
                        break;
                    }
                    if depth.ind > 0 {
                        if let CanonicalTerm::Global(tg) = target {
                            if fixed_globals_by_quant_hyp.contains(tg) {
                                continue;
                            }
                        }
                    }
                    let matched = match_schema_guards(ctx, &guard_lookup, schema, target, budget, &mut credit);
                    if matched.is_empty() {
                        continue;
                    }
                    let rec_score = score_target_recursive_positions(score_root, target, rec_pos);
                    let inv_score = 64usize.saturating_sub(rec_score.min(64));
                    let mut gen_terms: Vec<CanonicalTerm<G>> = bound_sets
                        .iter()
                        .copied()
                        .filter(|&bj| !fixed_by_quant_hyp.contains(&bj))
                        .take(MAX_GEN_BINDERS)
                        .map(CanonicalTerm::Bound)
                        .collect();
                    // Pillar 2: generalize companion Skolemized conjecture constants (`v_n__`,
                    // `v_i__`, `v_k__`, ...) alongside ambient binders up to `MAX_GEN_BINDERS`,
                    // skipping algebraic structure parameters pinned by a non-sort premise that
                    // does not mention `target` (e.g. `v_top__`/`v_bot__` in `bounded_quasi_semilattice`).
                    for comp in &global_sets {
                        if gen_terms.len() >= MAX_GEN_BINDERS {
                            break;
                        }
                        if comp == target {
                            continue;
                        }
                        if let CanonicalTerm::Global(cg) = comp {
                            let pinned_independently = prem_qf_guards.iter().any(|(_, ht, is_sort)| {
                                !*is_sort
                                    && contains_term(ht, comp, 0)
                                    && !contains_term(ht, target, 0)
                            });
                            if !pinned_independently
                                && !occurs_under_lam(goal_t, comp)
                                && !all_ctor_heads.contains(cg)
                                && !fixed_globals_by_quant_hyp.contains(cg)
                                && global_has_sort_guard.contains(cg)
                                && global_prem_occs.get(cg).copied().unwrap_or(0) <= 3
                            {
                                gen_terms.push(comp.clone());
                            }
                        }
                    }
                    let has_gen = !gen_terms.is_empty();
                    let occ_active = if allow_indgen && !schema.is_strong {
                        classify_target_occurrences(goal_t, target, rec_pos)
                            .filter(|v| (2..=4).contains(&v.len()))
                    } else {
                        None
                    };
                    for mg in matched {
                        push_cand_masked(
                            s_idx,
                            mg.param_vals.clone(),
                            mg.param_guard_refs.clone(),
                            target.clone(),
                            mg.target_guard_refs.clone(),
                            &mg.target_guard_terms,
                            gen_terms.clone(),
                            &combined_guards,
                            None,
                            None,
                            false,
                            (2 + strong_pen, inv_score, rank),
                        );
                        if has_gen {
                            push_cand_masked(
                                s_idx,
                                mg.param_vals.clone(),
                                mg.param_guard_refs.clone(),
                                target.clone(),
                                mg.target_guard_refs.clone(),
                                &mg.target_guard_terms,
                                Vec::new(),
                                &combined_guards,
                                None,
                                None,
                                false,
                                (3 + strong_pen, inv_score, rank),
                            );
                        }
                        if let Some(ref active_mask) = occ_active {
                            let has_active = active_mask.iter().any(|&a| a);
                            let has_passive = active_mask.iter().any(|&a| !a);
                            let mut passive_gen = Vec::with_capacity(
                                (1 + gen_terms.len()).min(MAX_GEN_BINDERS),
                            );
                            passive_gen.push(target.clone());
                            passive_gen.extend(
                                gen_terms.iter().take(MAX_GEN_BINDERS - 1).cloned(),
                            );
                            if has_active && has_passive {
                                push_cand_masked(
                                    s_idx,
                                    mg.param_vals.clone(),
                                    mg.param_guard_refs.clone(),
                                    target.clone(),
                                    mg.target_guard_refs.clone(),
                                    &mg.target_guard_terms,
                                    passive_gen,
                                    &combined_guards,
                                    None,
                                    Some(active_mask),
                                    true,
                                    (4 + strong_pen, inv_score, rank.saturating_mul(2)),
                                );
                                push_cand_masked(
                                    s_idx,
                                    mg.param_vals,
                                    mg.param_guard_refs,
                                    target.clone(),
                                    mg.target_guard_refs,
                                    &mg.target_guard_terms,
                                    gen_terms.clone(),
                                    &combined_guards,
                                    None,
                                    Some(active_mask),
                                    false,
                                    (4 + strong_pen, inv_score, rank.saturating_mul(2) + 1),
                                );
                            } else {
                                for occ_i in 0..active_mask.len().min(2) {
                                    let mut sub_mask = vec![false; active_mask.len()];
                                    sub_mask[occ_i] = true;
                                    push_cand_masked(
                                        s_idx,
                                        mg.param_vals.clone(),
                                        mg.param_guard_refs.clone(),
                                        target.clone(),
                                        mg.target_guard_refs.clone(),
                                        &mg.target_guard_terms,
                                        gen_terms.clone(),
                                        &combined_guards,
                                        None,
                                        Some(&sub_mask),
                                        false,
                                        (5 + strong_pen, inv_score, rank.saturating_mul(2) + occ_i),
                                    );
                                }
                            }
                        }
                    }
                }
            }

            // Indirect relational ground-constant induction (e.g. Isabelle `rev_finite_subset`
            // & `relpow_imp_rtrancl`: premise `A <= B` or `member(p, compow(n, R))` ties goal
            // constant `c_gen` to `c_ind`; rank `c_ind` by recursive position in `gt`!).
            for (s_idx, schema) in schemas.iter().enumerate() {
                let rec_pos = &rec_positions_by_schema[s_idx];
                let strong_pen = u8::from(schema.is_strong);
                for &(g_ref, ref gt, is_sort) in &prem_qf_guards {
                    if is_sort || !budget.prepay(1, &mut credit) {
                        continue;
                    }
                    let mut g_sets = BTreeSet::new();
                    collect_small_set_terms(ctx, gt, 0, &mut g_sets);
                    let g_globals: Vec<CanonicalTerm<G>> = g_sets
                        .into_iter()
                        .filter(|t| matches!(t, CanonicalTerm::Global(_)))
                        .collect();
                    for c_gen in &global_sets {
                        if !g_globals.contains(c_gen) {
                            continue;
                        }
                        for c_ind in &g_globals {
                            if c_ind == c_gen || global_sets.contains(c_ind) {
                                continue;
                            }
                            let ind_score = score_target_recursive_positions(gt, c_ind, rec_pos);
                            let inv_ind_score = 64usize.saturating_sub(ind_score.min(64));
                            for mg in match_schema_guards(ctx, &guard_lookup, schema, c_ind, budget, &mut credit) {
                                push_cand_masked(
                                    s_idx,
                                    mg.param_vals,
                                    mg.param_guard_refs,
                                    c_ind.clone(),
                                    mg.target_guard_refs,
                                    &mg.target_guard_terms,
                                    vec![c_gen.clone()],
                                    &combined_guards,
                                    Some((g_ref, gt)),
                                    None,
                                    false,
                                    (2 + strong_pen, inv_ind_score, s_idx),
                                );
                            }
                        }
                    }
                }
            }
        }

        // 3. Compound subterm generalization:
        //    (a) Repeated `App` subterms (`>= 2` occurrences, e.g. `add(mul(x, y), 0) = mul(x, y)`).
        //    (b) Tier-3 single-occurrence non-constructor `App` sitting directly in an active
        //        recursive position of `schema` (Vampire `isStructInductionTerm` / Zipperposition
        //        `terms_at_active_pos`, strictly `<= 2` at priority tier 5, zero Tier-2 overhead).
        if !matches!(goal_t, CanonicalTerm::Falsum) && term_size_bounded(goal_t, 128) <= 128 {
            let mut comp_rank = 0usize;
            for sub in &set_terms {
                if comp_rank >= 2 || !matches!(sub, CanonicalTerm::App(_, _)) {
                    continue;
                }
                if count_subterm_occurrences(goal_t, sub) < 2 {
                    continue;
                }
                for (s_idx, schema) in schemas.iter().enumerate() {
                    let strong_pen = u8::from(schema.is_strong);
                    for mg in match_schema_guards(ctx, &guard_lookup, schema, sub, budget, &mut credit) {
                        push_cand_masked(
                            s_idx,
                            mg.param_vals,
                            mg.param_guard_refs,
                            sub.clone(),
                            mg.target_guard_refs,
                            &mg.target_guard_terms,
                            Vec::new(),
                            &combined_guards,
                            None,
                            None,
                            false,
                            (2 + strong_pen, comp_rank, s_idx),
                        );
                        comp_rank += 1;
                    }
                }
            }
            if budget.is_tier3() && depth.ind == 0 {
                let mut single_rank = 0usize;
                for sub in &set_terms {
                    if single_rank >= 2 || !matches!(sub, CanonicalTerm::App(_, _)) {
                        continue;
                    }
                    if let CanonicalTerm::Global(head_g) = sub.application_spine().0 {
                        if all_ctor_heads.contains(head_g) {
                            continue;
                        }
                    }
                    if count_subterm_occurrences(goal_t, sub) != 1 {
                        continue;
                    }
                    for (s_idx, schema) in schemas.iter().enumerate() {
                        if single_rank >= 2 {
                            break;
                        }
                        let rec_pos = &rec_positions_by_schema[s_idx];
                        if score_target_recursive_positions(goal_t, sub, rec_pos) < 2 {
                            continue;
                        }
                        let strong_pen = u8::from(schema.is_strong);
                        for mg in match_schema_guards(ctx, &guard_lookup, schema, sub, budget, &mut credit) {
                            push_cand_masked(
                                s_idx,
                                mg.param_vals,
                                mg.param_guard_refs,
                                sub.clone(),
                                mg.target_guard_refs,
                                &mg.target_guard_terms,
                                Vec::new(),
                                &combined_guards,
                                None,
                                None,
                                false,
                                (5 + strong_pen, single_rank, s_idx),
                            );
                            single_rank += 1;
                            if single_rank >= 2 {
                                break;
                            }
                        }
                    }
                }
            }
        }

        out.sort_by_key(|c| c.priority);
        out
    }
}

fn build_conj_tree<G: Clone>(
    raw: &CanonicalTerm<G>,
    depth: usize,
    leaf_kinds: &[LeafKind],
    cursor: &mut usize,
    budget: &mut BudgetTracker,
) -> Option<ConjTree<G>> {
    if depth < 4 {
        if let Some((is_classical, a, b)) = extract_conj(raw) {
            let left = build_conj_tree(a, depth + 1, leaf_kinds, cursor, budget)?;
            let right = build_conj_tree(b, depth + 1, leaf_kinds, cursor, budget)?;
            return Some(ConjTree::Branch {
                is_classical,
                left: Box::new(left),
                right: Box::new(right),
            });
        }
    }
    let kind = *leaf_kinds.get(*cursor)?;
    *cursor += 1;
    let norm = beta_norm_checked(raw, budget)
        .or_else(|| beta_norm_checked_wide(raw, budget))
        .unwrap_or_else(|| raw.clone());
    Some(ConjTree::Leaf {
        raw: raw.clone(),
        norm,
        kind,
    })
}

fn collect_tree_leaves<'a, G>(
    tree: &'a ConjTree<G>,
    out: &mut Vec<(usize, &'a CanonicalTerm<G>, &'a CanonicalTerm<G>, LeafKind)>,
) {
    match tree {
        ConjTree::Leaf { raw, norm, kind } => {
            let id = out.len();
            out.push((id, raw, norm, *kind));
        }
        ConjTree::Branch { left, right, .. } => {
            collect_tree_leaves(left, out);
            collect_tree_leaves(right, out);
        }
    }
}

fn rebuild_conj_proof<G: Clone + Ord>(
    tree: &ConjTree<G>,
    ctx: &ProofContext<G>,
    leaf_proofs: &mut [Option<BuiltProof<G>>],
    cursor: &mut usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Attempt<G> {
    match tree {
        ConjTree::Leaf { raw, norm, .. } => {
            let idx = *cursor;
            *cursor += 1;
            let mut pf = leaf_proofs[idx]
                .take()
                .ok_or(IncompleteReason::ReconstructionLimit)?;
            if norm != raw {
                let raw_sc = check(ctx.scoped_term(raw))?;
                pf = rec.prove_convert_in(ctx, pf, &raw_sc).map_err(failure)?;
            }
            Ok(pf)
        }
        ConjTree::Branch {
            is_classical,
            left,
            right,
        } => {
            let l_pf = rebuild_conj_proof(left, ctx, leaf_proofs, cursor, rec)?;
            let r_pf = rebuild_conj_proof(right, ctx, leaf_proofs, cursor, rec)?;
            if *is_classical {
                rec.prove_classical_and_intro_in(ctx, l_pf, r_pf)
            } else {
                rec.prove_and_intro(l_pf, r_pf)
            }
            .map_err(failure)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_pre_post_step<G: Clone + Ord>(
    step: &PrePostStep<G>,
    pf: BuiltProof<G>,
    ctx: &ProofContext<G>,
    param_scs: &[ScopedCheckedCore<G>],
    pred_lam_sc: &ScopedCheckedCore<G>,
    target_sc: &ScopedCheckedCore<G>,
    cand: &IndCandidate<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Attempt<G> {
    match step {
        PrePostStep::ForallParam { param_index } => {
            let p_sc = param_scs
                .get(*param_index)
                .ok_or(IncompleteReason::ReconstructionLimit)?;
            rec.prove_forall_elim(pf, p_sc.clone()).map_err(failure)
        }
        PrePostStep::ParamGuard { guard_index, .. } => {
            let g_ref = *cand
                .param_guard_refs
                .get(*guard_index)
                .ok_or(IncompleteReason::ReconstructionLimit)?;
            let g_pf = materialize_fact(g_ref, ctx, rec).map_err(failure)?;
            rec.prove_imp_elim(pf, g_pf).map_err(failure)
        }
        PrePostStep::ForallP => rec
            .prove_forall_elim(pf, pred_lam_sc.clone())
            .map_err(failure),
        PrePostStep::ForallTarget => rec.prove_forall_elim(pf, target_sc.clone()).map_err(failure),
        PrePostStep::TargetGuard { guard_index, .. } => {
            let g_ref = *cand
                .target_guard_refs
                .get(*guard_index)
                .ok_or(IncompleteReason::ReconstructionLimit)?;
            let g_pf = materialize_fact(g_ref, ctx, rec).map_err(failure)?;
            rec.prove_imp_elim(pf, g_pf).map_err(failure)
        }
    }
}

fn prove_with_candidate<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    ctx: &ProofContext<G>,
    work_goal: &ScopedCheckedCore<G>,
    schema: &InductionSchema<G>,
    cand: &IndCandidate<G>,
    depth: Depth,
    search: &mut Search<'_, '_, G>,
) -> Attempt<G> {
    search.ready()?;
    let mut param_scs = Vec::with_capacity(cand.param_vals.len());
    for pv in &cand.param_vals {
        param_scs.push(check(ctx.scoped_term(pv))?);
    }
    let pred_lam_sc = check(ctx.scoped_term(&cand.pred_lam))?;
    let target_sc = check(ctx.scoped_term(&cand.target))?;

    let mut pf = materialize_fact(schema.source, ctx, search.rec).map_err(failure)?;
    for step in &schema.pre_steps {
        pf = apply_pre_post_step(
            step,
            pf,
            ctx,
            &param_scs,
            &pred_lam_sc,
            &target_sc,
            cand,
            search.rec,
        )?;
    }

    // Peel the `num_obligations` instantiated `Imp(ant, rest)` antecedents from `pf`.
    let mut raw_ants: Vec<CanonicalTerm<G>> = Vec::with_capacity(schema.num_obligations);
    let mut cur = pf.statement().term();
    for _ in 0..schema.num_obligations {
        let CanonicalTerm::Imp(ant, rest) = cur else {
            return Err(IncompleteReason::ReconstructionLimit);
        };
        raw_ants.push(ant.as_ref().clone());
        cur = rest.as_ref();
    }

    // Decompose every obligation into its PredGuard/Base/Step conjunction tree and β-normalize each leaf.
    let mut trees: Vec<ConjTree<G>> = Vec::with_capacity(schema.num_obligations);
    let mut all_leaves: Vec<(usize, CanonicalTerm<G>, CanonicalTerm<G>, LeafKind)> = Vec::new();
    for (ant, kinds) in raw_ants.iter().zip(schema.obligation_leaf_kinds.iter()) {
        let mut cursor = 0usize;
        let tree = build_conj_tree(ant, 0, kinds, &mut cursor, search.budget)
            .ok_or(IncompleteReason::ReconstructionLimit)?;
        if cursor != kinds.len() {
            return Err(IncompleteReason::ReconstructionLimit);
        }
        let mut local_leaves = Vec::new();
        collect_tree_leaves(&tree, &mut local_leaves);
        for (_, r, n, kind) in local_leaves {
            let gid = all_leaves.len();
            all_leaves.push((gid, r.clone(), n.clone(), kind));
        }
        trees.push(tree);
    }

    // Separate PredGuard (Phase 0), Base (Phase A, fail-fast!), and Step (Phase B) leaves.
    let guard_ids: Vec<usize> = all_leaves
        .iter()
        .filter(|(_, _, _, k)| *k == LeafKind::PredGuard)
        .map(|(id, _, _, _)| *id)
        .collect();
    let base_ids: Vec<usize> = all_leaves
        .iter()
        .filter(|(_, _, _, k)| *k == LeafKind::Base)
        .map(|(id, _, _, _)| *id)
        .collect();
    let step_ids: Vec<usize> = all_leaves
        .iter()
        .filter(|(_, _, _, k)| *k == LeafKind::Step)
        .map(|(id, _, _, _)| *id)
        .collect();
    if step_ids.is_empty() || (!schema.is_strong && base_ids.is_empty()) {
        return Err(IncompleteReason::ReconstructionLimit);
    }

    let mut leaf_proofs: Vec<Option<BuiltProof<G>>> = vec![None; all_leaves.len()];

    // Phase 0: Fail-fast predicate-compatibility guards (e.g. Coq `Proper(respectful(=, <=>), P)`).
    for &id in &guard_ids {
        search.ready()?;
        let cap = search.remaining().min(2_560);
        if cap == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
        let leaf_sc = check(ctx.scoped_term(&all_leaves[id].2))?;
        let leaf_pf = search.attempt(cap, |s| {
            prove_induction_subgoal(problem, ctx, &leaf_sc, depth, true, s)
        })?;
        leaf_proofs[id] = Some(leaf_pf);
    }

    // Phase A: Fail-fast Base obligations (skipped for single-obligation strong/WF induction).
    if !base_ids.is_empty() {
        let base_pct = if depth.ind == 0 { 50 } else { 35 };
        let base_cap_hi = if search.budget.is_tier3() {
            40_960
        } else {
            24_576
        };
        let mut base_rem = crate::engines::percent(search.remaining(), base_pct)
            .min(base_cap_hi)
            .max(1_536)
            .min(search.remaining());
        for (i, &id) in base_ids.iter().enumerate() {
            search.ready()?;
            if base_rem == 0 {
                return Err(IncompleteReason::BudgetExhausted);
            }
            let rem_bases = base_ids.len() - i;
            let cap = (base_rem / rem_bases)
                .max(1_024.min(base_rem))
                .min(search.remaining());
            let before = search.remaining();
            let leaf_sc = check(ctx.scoped_term(&all_leaves[id].2))?;
            let leaf_pf = search.attempt(cap, |s| {
                prove_induction_subgoal(problem, ctx, &leaf_sc, depth, true, s)
            })?;
            base_rem = base_rem.saturating_sub(before.saturating_sub(search.remaining()));
            leaf_proofs[id] = Some(leaf_pf);
        }
    }

    // Phase B: Step obligations!
    for (i, &id) in step_ids.iter().enumerate() {
        search.ready()?;
        let rem_steps = step_ids.len() - i;
        let cap = (search.remaining() / rem_steps)
            .max(1_024)
            .min(search.remaining());
        let leaf_sc = check(ctx.scoped_term(&all_leaves[id].2))?;
        let leaf_pf = search.attempt(cap, |s| {
            prove_induction_subgoal(problem, ctx, &leaf_sc, depth, false, s)
        })?;
        leaf_proofs[id] = Some(leaf_pf);
    }

    // Recombine obligations and feed them to `pf`.
    let mut leaf_cursor = 0usize;
    for tree in &trees {
        let ant_pf = rebuild_conj_proof(tree, ctx, &mut leaf_proofs, &mut leaf_cursor, search.rec)?;
        pf = search.rec.prove_imp_elim(pf, ant_pf).map_err(failure)?;
    }

    for step in &schema.post_steps {
        pf = apply_pre_post_step(
            step,
            pf,
            ctx,
            &param_scs,
            &pred_lam_sc,
            &target_sc,
            cand,
            search.rec,
        )?;
    }

    // `pf` now proves `pred_lam @ target`. Perform exact outer β-step to
    // `∀y_1..y_r. H_1 => ... => H_q => work_goal` (preserving inner subterms bit-for-bit
    // so `hyp_guard`s match without spurious η-drift!) and discharge binders & guards.
    let raw_concl = pf.statement().term().clone();
    if &raw_concl != work_goal.term() {
        let reduced = if let CanonicalTerm::App(f, arg) = &raw_concl {
            if let CanonicalTerm::Lam(_, body) = f.as_ref() {
                Some(felix_core::instantiate_canonical(arg, body))
            } else {
                beta_norm_checked(&raw_concl, search.budget)
                    .or_else(|| beta_norm_checked_wide(&raw_concl, search.budget))
            }
        } else {
            beta_norm_checked(&raw_concl, search.budget)
                .or_else(|| beta_norm_checked_wide(&raw_concl, search.budget))
        }
        .ok_or(IncompleteReason::ReconstructionLimit)?;
        if reduced != raw_concl {
            let red_sc = check(ctx.scoped_term(&reduced))?;
            pf = search
                .rec
                .prove_convert_in(ctx, pf, &red_sc)
                .map_err(failure)?;
        }
    }
    for gen_t in &cand.gen_terms {
        let gen_sc = check(ctx.scoped_term(gen_t))?;
        pf = search
            .rec
            .prove_forall_elim(pf, gen_sc)
            .map_err(failure)?;
    }
    for &h_ref in &cand.hyp_guard_refs {
        let h_pf = materialize_fact(h_ref, ctx, search.rec).map_err(failure)?;
        pf = search.rec.prove_imp_elim(pf, h_pf).map_err(failure)?;
    }

    if pf.statement().term() != work_goal.term() {
        pf = search
            .rec
            .prove_convert_in(ctx, pf, work_goal)
            .map_err(failure)?;
    }
    Ok(pf)
}

fn synthesize_binary_candidates_in_ctx<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal_t: &CanonicalTerm<G>,
    derived_instances: &BTreeSet<CanonicalTerm<G>>,
    problem: &SolverProblem<'_, G>,
    taut_flags: &[bool],
    schemas: &[&BinaryRelIndSchema<G>],
    exclude_hyps: &[&CanonicalTerm<G>],
    budget: &mut BudgetTracker,
) -> Vec<BinaryIndCandidate<G>> {
    let mut credit = 0usize;
    let mut local_qf_hyps: Vec<(FactRef, CanonicalTerm<G>, bool)> = Vec::new();
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if !budget.prepay(1, &mut credit) {
            break;
        }
        let ht = h.term();
        if ht == goal_t
            || derived_instances.contains(ht)
            || exclude_hyps.iter().any(|ex| *ex == ht)
            || term_size_bounded(ht, MAX_GUARD_SIZE + 1) > MAX_GUARD_SIZE
            || !is_quantifier_free(ht)
        {
            continue;
        }
        let is_sort = is_unary_sort_guard(ht).is_some();
        local_qf_hyps.push((hyp_ref(ctx, ix), ht.clone(), is_sort));
    }

    let mut set_terms: BTreeSet<CanonicalTerm<G>> = BTreeSet::new();
    let mut falsum_seed_hyp: Option<(FactRef, CanonicalTerm<G>)> = None;
    if matches!(goal_t, CanonicalTerm::Falsum) {
        if let Some((fref, ht, _)) = local_qf_hyps
            .iter()
            .find(|(_, _, is_sort)| !*is_sort)
            .or_else(|| local_qf_hyps.first())
        {
            collect_small_set_terms(ctx, ht, 0, &mut set_terms);
            falsum_seed_hyp = Some((*fref, ht.clone()));
        }
    } else {
        collect_small_set_terms(ctx, goal_t, 0, &mut set_terms);
    }

    let mut bound_sets: Vec<usize> = set_terms
        .iter()
        .filter_map(|t| match t {
            CanonicalTerm::Bound(bi) => Some(*bi),
            _ => None,
        })
        .collect();
    bound_sets.sort_unstable_by_key(|&bi| std::cmp::Reverse(bi));
    bound_sets.truncate(6);

    let global_sets: Vec<CanonicalTerm<G>> = set_terms
        .iter()
        .filter(|t| matches!(t, CanonicalTerm::Global(_)))
        .take(4)
        .cloned()
        .collect();

    let mut combined_guards = local_qf_hyps;
    if !global_sets.is_empty() && problem.premises.len() <= 256 {
        let mut prem_cnt = 0usize;
        for (ix, p) in problem.premises.iter().enumerate() {
            if prem_cnt >= 12 || !budget.prepay(1, &mut credit) {
                break;
            }
            if taut_flags.get(ix).copied().unwrap_or(false) {
                continue;
            }
            let pt = p.fact.term();
            if pt == goal_t
                || term_size_bounded(pt, MAX_GUARD_SIZE + 1) > MAX_GUARD_SIZE
                || !is_quantifier_free(pt)
            {
                continue;
            }
            if global_sets.iter().any(|g| contains_term(pt, g, 0)) {
                let is_sort = is_unary_sort_guard(pt).is_some();
                combined_guards.push((FactRef::Premise(ix), pt.clone(), is_sort));
                prem_cnt += 1;
            }
        }
    }

    let lookup = GuardLookup::build(ctx, problem.premises, taut_flags, budget, &mut credit);
    let mut out: Vec<BinaryIndCandidate<G>> = Vec::new();
    let mut seen_keys: BTreeSet<(usize, Vec<CanonicalTerm<G>>, [CanonicalTerm<G>; 2], CanonicalTerm<G>)> =
        BTreeSet::new();

    for (s_idx, schema) in schemas.iter().enumerate() {
        let strong_pen = u8::from(schema.is_strong);
        let matched = match_binary_schema_guards(ctx, &lookup, schema, budget, &mut credit);
        for (m_rank, mg) in matched.into_iter().enumerate() {
            let [ref t1, ref t2] = mg.targets;
            let gen_terms: Vec<CanonicalTerm<G>> = bound_sets
                .iter()
                .copied()
                .map(CanonicalTerm::Bound)
                .filter(|b| b != t1 && b != t2)
                .take(MAX_GEN_BINDERS)
                .collect();

            let mut try_variants: Vec<(Vec<CanonicalTerm<G>>, u8)> = Vec::new();
            if !gen_terms.is_empty() {
                try_variants.push((gen_terms, 1 + strong_pen));
            }
            try_variants.push((Vec::new(), 2 + strong_pen));

            for (g_terms, tier) in try_variants {
                let mut hyp_guard_refs: Vec<FactRef> = Vec::new();
                let mut hyp_guard_terms: Vec<CanonicalTerm<G>> = Vec::new();
                let mut non_sort_cnt = 0usize;
                if let Some((fref, ref ht)) = falsum_seed_hyp {
                    if !mg.target_guard_terms.contains(ht) {
                        hyp_guard_refs.push(fref);
                        hyp_guard_terms.push(ht.clone());
                        non_sort_cnt += 1;
                    }
                }
                for (fref, ht, is_sort) in &combined_guards {
                    if !*is_sort || hyp_guard_terms.len() >= 8 {
                        continue;
                    }
                    if mg.target_guard_terms.contains(ht) || hyp_guard_terms.contains(ht) {
                        continue;
                    }
                    if let Some(arg) = is_unary_sort_guard(ht) {
                        if g_terms.contains(arg) {
                            hyp_guard_refs.push(*fref);
                            hyp_guard_terms.push(ht.clone());
                        }
                    }
                }
                for (fref, ht, is_sort) in &combined_guards {
                    if *is_sort || non_sort_cnt >= 4 || hyp_guard_terms.len() >= 8 {
                        continue;
                    }
                    if mg.target_guard_terms.contains(ht) || hyp_guard_terms.contains(ht) {
                        continue;
                    }
                    if contains_term(ht, t1, 0)
                        || contains_term(ht, t2, 0)
                        || g_terms.iter().any(|gt| contains_term(ht, gt, 0))
                    {
                        hyp_guard_refs.push(*fref);
                        hyp_guard_terms.push(ht.clone());
                        non_sort_cnt += 1;
                    }
                }

                // Also emit clean unguarded `P(x1, x2) = goal[t1:=x1, t2:=x2]` ahead of
                // extra-guarded variants when `g_terms.is_empty()` and goal is non-Falsum, so
                // unrelated hypotheses mentioning `t1`/`t2` never poison direct relational induction.
                if g_terms.is_empty()
                    && !matches!(goal_t, CanonicalTerm::Falsum)
                    && !hyp_guard_terms.is_empty()
                {
                    if let Some(clean_lam) =
                        build_binary_generalized_pred(ctx, goal_t, t1, t2, &[], &[])
                    {
                        if seen_keys.insert((
                            s_idx,
                            mg.param_vals.clone(),
                            mg.targets.clone(),
                            clean_lam.clone(),
                        )) {
                            out.push(BinaryIndCandidate {
                                schema_idx: s_idx,
                                param_vals: mg.param_vals.clone(),
                                param_guard_refs: mg.param_guard_refs.clone(),
                                targets: mg.targets.clone(),
                                target_guard_refs: mg.target_guard_refs.clone(),
                                pred_lam: clean_lam,
                                gen_terms: Vec::new(),
                                hyp_guard_refs: Vec::new(),
                                priority: (tier, s_idx, m_rank),
                            });
                        }
                    }
                }
                if let Some(pred_lam) = build_binary_generalized_pred(
                    ctx,
                    goal_t,
                    t1,
                    t2,
                    &g_terms,
                    &hyp_guard_terms,
                ) {
                    if seen_keys.insert((
                        s_idx,
                        mg.param_vals.clone(),
                        mg.targets.clone(),
                        pred_lam.clone(),
                    )) {
                        let extra_pen = u8::from(
                            g_terms.is_empty()
                                && !matches!(goal_t, CanonicalTerm::Falsum)
                                && !hyp_guard_terms.is_empty(),
                        );
                        out.push(BinaryIndCandidate {
                            schema_idx: s_idx,
                            param_vals: mg.param_vals.clone(),
                            param_guard_refs: mg.param_guard_refs.clone(),
                            targets: mg.targets.clone(),
                            target_guard_refs: mg.target_guard_refs.clone(),
                            pred_lam,
                            gen_terms: g_terms,
                            hyp_guard_refs,
                            priority: (tier + extra_pen, s_idx, m_rank),
                        });
                    }
                }
            }
        }
    }
    out.sort_by_key(|c| c.priority);
    out
}

#[allow(clippy::too_many_arguments)]
fn apply_binary_pre_post_step<G: Clone + Ord>(
    step: &BinaryPrePostStep<G>,
    pf: BuiltProof<G>,
    ctx: &ProofContext<G>,
    param_scs: &[ScopedCheckedCore<G>],
    pred_lam_sc: &ScopedCheckedCore<G>,
    target_scs: &[ScopedCheckedCore<G>; 2],
    cand: &BinaryIndCandidate<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Attempt<G> {
    match step {
        BinaryPrePostStep::ForallParam { param_index } => {
            let p_sc = param_scs
                .get(*param_index)
                .ok_or(IncompleteReason::ReconstructionLimit)?;
            rec.prove_forall_elim(pf, p_sc.clone()).map_err(failure)
        }
        BinaryPrePostStep::ParamGuard { guard_index, .. } => {
            let g_ref = *cand
                .param_guard_refs
                .get(*guard_index)
                .ok_or(IncompleteReason::ReconstructionLimit)?;
            let g_pf = materialize_fact(g_ref, ctx, rec).map_err(failure)?;
            rec.prove_imp_elim(pf, g_pf).map_err(failure)
        }
        BinaryPrePostStep::ForallP => rec
            .prove_forall_elim(pf, pred_lam_sc.clone())
            .map_err(failure),
        BinaryPrePostStep::ForallTarget { target_index } => rec
            .prove_forall_elim(pf, target_scs[*target_index].clone())
            .map_err(failure),
        BinaryPrePostStep::TargetGuard { guard_index, .. } => {
            let g_ref = *cand
                .target_guard_refs
                .get(*guard_index)
                .ok_or(IncompleteReason::ReconstructionLimit)?;
            let g_pf = materialize_fact(g_ref, ctx, rec).map_err(failure)?;
            rec.prove_imp_elim(pf, g_pf).map_err(failure)
        }
    }
}

fn prove_with_binary_candidate<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    ctx: &ProofContext<G>,
    work_goal: &ScopedCheckedCore<G>,
    schema: &BinaryRelIndSchema<G>,
    cand: &BinaryIndCandidate<G>,
    depth: Depth,
    search: &mut Search<'_, '_, G>,
) -> Attempt<G> {
    search.ready()?;
    let mut param_scs = Vec::with_capacity(cand.param_vals.len());
    for pv in &cand.param_vals {
        param_scs.push(check(ctx.scoped_term(pv))?);
    }
    let pred_lam_sc = check(ctx.scoped_term(&cand.pred_lam))?;
    let target_scs = [
        check(ctx.scoped_term(&cand.targets[0]))?,
        check(ctx.scoped_term(&cand.targets[1]))?,
    ];

    let mut pf = materialize_fact(schema.source, ctx, search.rec).map_err(failure)?;
    for step in &schema.pre_steps {
        pf = apply_binary_pre_post_step(
            step,
            pf,
            ctx,
            &param_scs,
            &pred_lam_sc,
            &target_scs,
            cand,
            search.rec,
        )?;
    }

    let mut raw_ants: Vec<CanonicalTerm<G>> = Vec::with_capacity(schema.num_obligations);
    let mut cur = pf.statement().term();
    for _ in 0..schema.num_obligations {
        let CanonicalTerm::Imp(ant, rest) = cur else {
            return Err(IncompleteReason::ReconstructionLimit);
        };
        raw_ants.push(ant.as_ref().clone());
        cur = rest.as_ref();
    }

    let mut trees: Vec<ConjTree<G>> = Vec::with_capacity(schema.num_obligations);
    let mut all_leaves: Vec<(usize, CanonicalTerm<G>, CanonicalTerm<G>, LeafKind)> = Vec::new();
    for (ant, kinds) in raw_ants.iter().zip(schema.obligation_leaf_kinds.iter()) {
        let mut cursor = 0usize;
        let tree = build_conj_tree(ant, 0, kinds, &mut cursor, search.budget)
            .ok_or(IncompleteReason::ReconstructionLimit)?;
        if cursor != kinds.len() {
            return Err(IncompleteReason::ReconstructionLimit);
        }
        let mut local_leaves = Vec::new();
        collect_tree_leaves(&tree, &mut local_leaves);
        for (_, r, n, kind) in local_leaves {
            let gid = all_leaves.len();
            all_leaves.push((gid, r.clone(), n.clone(), kind));
        }
        trees.push(tree);
    }

    let guard_ids: Vec<usize> = all_leaves
        .iter()
        .filter(|(_, _, _, k)| *k == LeafKind::PredGuard)
        .map(|(id, _, _, _)| *id)
        .collect();
    let base_ids: Vec<usize> = all_leaves
        .iter()
        .filter(|(_, _, _, k)| *k == LeafKind::Base)
        .map(|(id, _, _, _)| *id)
        .collect();
    let step_ids: Vec<usize> = all_leaves
        .iter()
        .filter(|(_, _, _, k)| *k == LeafKind::Step)
        .map(|(id, _, _, _)| *id)
        .collect();
    if step_ids.is_empty() || (!schema.is_strong && base_ids.is_empty()) {
        return Err(IncompleteReason::ReconstructionLimit);
    }

    let mut leaf_proofs: Vec<Option<BuiltProof<G>>> = vec![None; all_leaves.len()];

    for &id in &guard_ids {
        search.ready()?;
        let cap = search.remaining().min(2_560);
        if cap == 0 {
            return Err(IncompleteReason::BudgetExhausted);
        }
        let leaf_sc = check(ctx.scoped_term(&all_leaves[id].2))?;
        let leaf_pf = search.attempt(cap, |s| {
            prove_induction_subgoal(problem, ctx, &leaf_sc, depth, true, s)
        })?;
        leaf_proofs[id] = Some(leaf_pf);
    }

    if !base_ids.is_empty() {
        let base_cap_hi = if search.budget.is_tier3() {
            40_960
        } else {
            24_576
        };
        let mut base_rem = crate::engines::percent(search.remaining(), 50)
            .min(base_cap_hi)
            .max(1_536)
            .min(search.remaining());
        for (i, &id) in base_ids.iter().enumerate() {
            search.ready()?;
            if base_rem == 0 {
                return Err(IncompleteReason::BudgetExhausted);
            }
            let rem_bases = base_ids.len() - i;
            let cap = (base_rem / rem_bases)
                .max(1_024.min(base_rem))
                .min(search.remaining());
            let before = search.remaining();
            let leaf_sc = check(ctx.scoped_term(&all_leaves[id].2))?;
            let leaf_pf = search.attempt(cap, |s| {
                prove_induction_subgoal(problem, ctx, &leaf_sc, depth, true, s)
            })?;
            base_rem = base_rem.saturating_sub(before.saturating_sub(search.remaining()));
            leaf_proofs[id] = Some(leaf_pf);
        }
    }

    for (i, &id) in step_ids.iter().enumerate() {
        search.ready()?;
        let rem_steps = step_ids.len() - i;
        let cap = (search.remaining() / rem_steps)
            .max(1_024)
            .min(search.remaining());
        let leaf_sc = check(ctx.scoped_term(&all_leaves[id].2))?;
        let leaf_pf = search.attempt(cap, |s| {
            prove_induction_subgoal(problem, ctx, &leaf_sc, depth, false, s)
        })?;
        leaf_proofs[id] = Some(leaf_pf);
    }

    let mut leaf_cursor = 0usize;
    for tree in &trees {
        let ant_pf = rebuild_conj_proof(tree, ctx, &mut leaf_proofs, &mut leaf_cursor, search.rec)?;
        pf = search.rec.prove_imp_elim(pf, ant_pf).map_err(failure)?;
    }

    for step in &schema.post_steps {
        pf = apply_binary_pre_post_step(
            step,
            pf,
            ctx,
            &param_scs,
            &pred_lam_sc,
            &target_scs,
            cand,
            search.rec,
        )?;
    }

    // `pf` now proves `(pred_lam @ t1) @ t2`. Perform exact 2-step outer β-reduction to
    // `∀y_1..y_r. H_1 => ... => H_q => work_goal` via `prove_convert_in`.
    let raw_concl = pf.statement().term().clone();
    if &raw_concl != work_goal.term() {
        let reduced = if let CanonicalTerm::App(f1, arg2) = &raw_concl {
            if let CanonicalTerm::App(f0, arg1) = f1.as_ref() {
                if let CanonicalTerm::Lam(_, inner_lam) = f0.as_ref() {
                    let step1 = felix_core::instantiate_canonical(arg1, inner_lam);
                    if let CanonicalTerm::Lam(_, body2) = &step1 {
                        Some(felix_core::instantiate_canonical(arg2, body2))
                    } else {
                        beta_norm_checked(&raw_concl, search.budget)
                            .or_else(|| beta_norm_checked_wide(&raw_concl, search.budget))
                    }
                } else {
                    beta_norm_checked(&raw_concl, search.budget)
                        .or_else(|| beta_norm_checked_wide(&raw_concl, search.budget))
                }
            } else {
                beta_norm_checked(&raw_concl, search.budget)
                    .or_else(|| beta_norm_checked_wide(&raw_concl, search.budget))
            }
        } else {
            beta_norm_checked(&raw_concl, search.budget)
                .or_else(|| beta_norm_checked_wide(&raw_concl, search.budget))
        }
        .ok_or(IncompleteReason::ReconstructionLimit)?;
        if reduced != raw_concl {
            let red_sc = check(ctx.scoped_term(&reduced))?;
            pf = search
                .rec
                .prove_convert_in(ctx, pf, &red_sc)
                .map_err(failure)?;
        }
    }
    for gen_t in &cand.gen_terms {
        let gen_sc = check(ctx.scoped_term(gen_t))?;
        pf = search
            .rec
            .prove_forall_elim(pf, gen_sc)
            .map_err(failure)?;
    }
    for &h_ref in &cand.hyp_guard_refs {
        let h_pf = materialize_fact(h_ref, ctx, search.rec).map_err(failure)?;
        pf = search.rec.prove_imp_elim(pf, h_pf).map_err(failure)?;
    }

    if pf.statement().term() != work_goal.term() {
        pf = search
            .rec
            .prove_convert_in(ctx, pf, work_goal)
            .map_err(failure)?;
    }
    Ok(pf)
}

/// 0-TCB classical pair-exhaustion bridge for 2-ary relational induction on Skolemized
/// pair constants (e.g. `v_p__` in Isabelle `Transitive_Closure.trancl_mono`).
#[allow(clippy::too_many_arguments)]
fn prove_with_pair_exhaustion_bridge<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    ctx: &ProofContext<G>,
    work_goal: &ScopedCheckedCore<G>,
    derived_instances: &BTreeSet<CanonicalTerm<G>>,
    schema: &BinaryRelIndSchema<G>,
    exh: &PairExhaustionAxiom<G>,
    outer_head: Option<&G>,
    p_term: &CanonicalTerm<G>,
    y_guard_ref: Option<FactRef>,
    depth: Depth,
    search: &mut Search<'_, '_, G>,
) -> Attempt<G> {
    search.ready()?;
    let not_goal_t = CanonicalTerm::Not(Arc::new(work_goal.term().clone()));
    let not_goal_sc = check(ctx.scoped_term(&not_goal_t))?;
    let ctx1 = ctx.extend_hypothesis(not_goal_sc);
    let ctx_a = ctx1.extend_binder(CoreType::Set);
    let (ga_sc, ctx_ga) = if let Some(ref ag) = exh.a_guard {
        let sc = check(ctx_a.scoped_term(ag))?;
        let next = ctx_a.extend_hypothesis(sc.clone());
        (Some(sc), next)
    } else {
        (None, ctx_a.clone())
    };
    let ctx_b = ctx_ga.extend_binder(CoreType::Set);
    let (gb_sc, ctx_gb) = if let Some(ref bg) = exh.b_guard {
        let sc = check(ctx_b.scoped_term(bg))?;
        let next = ctx_b.extend_hypothesis(sc.clone());
        (Some(sc), next)
    } else {
        (None, ctx_b.clone())
    };

    let p_s2 = felix_core::shift_canonical(2, 0, p_term);
    let pair_ab = CanonicalTerm::App(
        Arc::new(CanonicalTerm::App(
            Arc::new(CanonicalTerm::Global(exh.ctor_head.clone())),
            Arc::new(CanonicalTerm::Bound(1)),
        )),
        Arc::new(CanonicalTerm::Bound(0)),
    );
    let eq_t = if exh.eq_flipped {
        CanonicalTerm::Eq(
            CoreType::Set,
            Arc::new(pair_ab.clone()),
            Arc::new(p_s2.clone()),
        )
    } else {
        CanonicalTerm::Eq(
            CoreType::Set,
            Arc::new(p_s2.clone()),
            Arc::new(pair_ab.clone()),
        )
    };
    let eq_sc = check(ctx_gb.scoped_term(&eq_t))?;
    let ctx_ab = ctx_gb.extend_hypothesis(eq_sc.clone());

    let goal_s2 = felix_core::shift_canonical(2, 0, work_goal.term());
    let Some(goal_pred_body) = build_leibniz_pred(&goal_s2, &p_s2) else {
        return Err(IncompleteReason::Saturated);
    };
    let (goal_ab_t, goal_changed) = replace_subterm(&goal_s2, &p_s2, &pair_ab, 0);
    if !goal_changed {
        return Err(IncompleteReason::Saturated);
    }

    // Rewrite up to 4 compact `outer_head`-matching facts mentioning `p_term` using `h_eq`,
    // cutting each rewritten `p -> ctor(a, b)` fact into `ctx_cur` so `match_binary_schema_guards`
    // immediately binds `(Bound(1), Bound(0))`.
    let taut_flags = search.tautology_premises.as_deref().unwrap_or(&[]);
    let mut matching_facts: Vec<(FactRef, CanonicalTerm<G>)> = Vec::new();
    for (ix, h) in ctx.hypotheses().iter().enumerate() {
        if matching_facts.len() >= 4 {
            break;
        }
        let ht = h.term();
        let head_ok = outer_head.is_none_or(|oh| {
            matches!(ht.application_spine().0, CanonicalTerm::Global(g) if g == oh)
        });
        if head_ok
            && term_size_bounded(ht, MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE
            && contains_term(ht, p_term, 0)
        {
            matching_facts.push((hyp_ref(ctx, ix), ht.clone()));
        }
    }
    for (ix, p) in problem.premises.iter().enumerate() {
        if matching_facts.len() >= 4 {
            break;
        }
        if taut_flags.get(ix).copied().unwrap_or(false) {
            continue;
        }
        let pt = p.fact.term();
        let head_ok = outer_head.is_none_or(|oh| {
            matches!(pt.application_spine().0, CanonicalTerm::Global(g) if g == oh)
        });
        if head_ok
            && term_size_bounded(pt, MAX_GUARD_SIZE + 1) <= MAX_GUARD_SIZE
            && contains_term(pt, p_term, 0)
        {
            matching_facts.push((FactRef::Premise(ix), pt.clone()));
        }
    }
    if matching_facts.is_empty() {
        return Err(IncompleteReason::Saturated);
    }

    let mut ctx_cur = ctx_ab.clone();
    let mut cuts: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)> = Vec::new();
    for (f_ref, orig_t) in matching_facts {
        let orig_s2 = felix_core::shift_canonical(2, 0, &orig_t);
        let Some(pred_body) = build_leibniz_pred(&orig_s2, &p_s2) else {
            continue;
        };
        let (rew_t, changed) = replace_subterm(&orig_s2, &p_s2, &pair_ab, 0);
        if !changed {
            continue;
        }
        let Ok(rew_sc) = ctx_cur.scoped_term(&rew_t) else {
            continue;
        };
        let orig_pf = materialize_fact(f_ref, &ctx_cur, search.rec).map_err(failure)?;
        let eq_raw = search
            .rec
            .use_hypothesis_in(&ctx_cur, cuts.len())
            .map_err(failure)?;
        let eq_fwd = if exh.eq_flipped {
            search
                .rec
                .prove_symm_in(&ctx_cur, eq_raw)
                .map_err(failure)?
        } else {
            eq_raw
        };
        let rew_pf = search
            .rec
            .prove_subst_eq_in(&ctx_cur, orig_pf, eq_fwd, &pred_body, &rew_t)
            .map_err(failure)?;
        ctx_cur = ctx_cur.extend_hypothesis(rew_sc.clone());
        cuts.push((rew_sc, rew_pf));
    }
    if cuts.is_empty() {
        return Err(IncompleteReason::Saturated);
    }

    let goal_ab_sc = check(ctx_cur.scoped_term(&goal_ab_t))?;
    let not_goal_s2 = felix_core::shift_canonical(2, 0, &not_goal_t);
    let cands = synthesize_binary_candidates_in_ctx(
        &ctx_cur,
        goal_ab_sc.term(),
        derived_instances,
        problem,
        taut_flags,
        &[schema],
        &[eq_sc.term(), &not_goal_s2],
        search.budget,
    );
    if cands.is_empty() {
        return Err(IncompleteReason::Saturated);
    }

    let mut cur_pf = {
        let mut last_err = IncompleteReason::Saturated;
        let mut solved = None;
        let to_try: Vec<BinaryIndCandidate<G>> = cands.into_iter().take(2).collect();
        let total = to_try.len();
        for (idx, cand) in to_try.into_iter().enumerate() {
            search.ready()?;
            let left = total - idx;
            let share = (search.remaining() / left)
                .max(1_536)
                .min(search.remaining());
            match search.attempt(share, |s| {
                prove_with_binary_candidate(problem, &ctx_cur, &goal_ab_sc, schema, &cand, depth, s)
            }) {
                Ok(pf) => {
                    solved = Some(pf);
                    break;
                }
                Err(e) if e.is_rejected() => return Err(e),
                Err(e) => last_err = e,
            }
        }
        let Some(pf) = solved else {
            return Err(last_err);
        };
        pf
    };

    // Unwind rewritten fact cuts back to `ctx_ab`.
    for (cut_sc, cut_pf) in cuts.into_iter().rev() {
        let imp_pf = search
            .rec
            .prove_imp_intro(cut_sc, cur_pf)
            .map_err(failure)?;
        cur_pf = search.rec.prove_imp_elim(imp_pf, cut_pf).map_err(failure)?;
    }

    // Rewrite `goal(pair_ab)` back to `goal(p_s2)` via `pair_ab = p_s2` in `ctx_ab`.
    let eq_raw_ab = search.rec.use_hypothesis_in(&ctx_ab, 0).map_err(failure)?;
    let eq_bwd_ab = if exh.eq_flipped {
        eq_raw_ab
    } else {
        search
            .rec
            .prove_symm_in(&ctx_ab, eq_raw_ab)
            .map_err(failure)?
    };
    let pf_goal_s2 = search
        .rec
        .prove_subst_eq_in(&ctx_ab, cur_pf, eq_bwd_ab, &goal_pred_body, &goal_s2)
        .map_err(failure)?;

    let not_goal_ix = 1 + usize::from(gb_sc.is_some()) + usize::from(ga_sc.is_some());
    let h_not_goal_pf = search
        .rec
        .use_hypothesis_in(&ctx_ab, not_goal_ix)
        .map_err(failure)?;
    let pf_bot = search
        .rec
        .prove_not_elim_in(&ctx_ab, pf_goal_s2, h_not_goal_pf)
        .map_err(failure)?;

    let mut pf = search
        .rec
        .prove_not_intro_in(&ctx_gb, eq_sc, pf_bot)
        .map_err(failure)?;
    if let Some(gb) = gb_sc {
        pf = search.rec.prove_imp_intro(gb, pf).map_err(failure)?;
    }
    pf = search
        .rec
        .prove_forall_intro_in(&ctx_ga, CoreType::Set, pf)
        .map_err(failure)?;
    if let Some(ga) = ga_sc {
        pf = search.rec.prove_imp_intro(ga, pf).map_err(failure)?;
    }
    let inner_pf = search
        .rec
        .prove_forall_intro_in(&ctx1, CoreType::Set, pf)
        .map_err(failure)?;

    let mut neg_pf = materialize_fact(exh.source, &ctx1, search.rec).map_err(failure)?;
    let p_sc1 = check(ctx1.scoped_term(p_term))?;
    neg_pf = search
        .rec
        .prove_forall_elim(neg_pf, p_sc1)
        .map_err(failure)?;
    if let Some(yg_ref) = y_guard_ref {
        let yg_pf = materialize_fact(yg_ref, &ctx1, search.rec).map_err(failure)?;
        neg_pf = search.rec.prove_imp_elim(neg_pf, yg_pf).map_err(failure)?;
    }
    let pf_bot1 = search
        .rec
        .prove_not_elim_in(&ctx1, inner_pf, neg_pf)
        .map_err(failure)?;
    search
        .rec
        .prove_by_contradiction_in(ctx, work_goal, pf_bot1)
        .map_err(failure)
}

/// Prove a single Base or Step induction subgoal: try ultra-fast `direct -> congruence ->
/// superposition` first (avoiding HO preprocessing bloat on FO-provable leaves), then fall
/// back to `search.descend(..., depth.next_ind())` to unlock nested 2-level induction and
/// HO definition unfolding/extensionality!
fn prove_induction_subgoal<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    ctx: &ProofContext<G>,
    leaf_sc: &ScopedCheckedCore<G>,
    depth: Depth,
    is_base: bool,
    search: &mut Search<'_, '_, G>,
) -> Attempt<G> {
    let sub = SolverProblem {
        ctx,
        goal: leaf_sc,
        ..*problem
    };
    if let Ok(pf) = search.leaf(&sub, 1, crate::engines::direct::run) {
        return Ok(pf);
    }
    search.ready()?;
    let cong_cap = (search.remaining() / 8).clamp(64, 512).min(search.remaining());
    if cong_cap > 0 {
        match search.leaf(&sub, cong_cap, crate::engines::congruence::run) {
            Ok(pf) => return Ok(pf),
            Err(e) if e.is_rejected() => return Err(e),
            Err(_) => search.ready()?,
        }
    }

    // Fast FO superposition probe: when the subgoal itself is pure first-order (true for the
    // vast majority of Peano/list/set induction Base & Step obligations!), strip ALL higher-order
    // premises (including `ax_ind`, `cong_*`, and `$o`-tautologies!) so `superposition` runs in
    // pure first-order mode without flexible variable-head `HoApp(P, ...)` explosion!
    // Computed lazily once per `ho_reduce::run` with full `BudgetTracker` metering.
    let can_nest = depth.ind + 1 < MAX_IND_DEPTH;
    let mut ho_credit = 0usize;
    let leaf_has_ho =
        crate::dag::term_is_higher_order(ctx, leaf_sc.term(), search.budget, &mut ho_credit)
            .unwrap_or(true);
    let mut ctx_has_ho = ctx.types().iter().any(|ty| *ty != CoreType::Set);
    if !leaf_has_ho && !ctx_has_ho {
        for h in ctx.hypotheses() {
            if crate::dag::term_is_higher_order(ctx, h.term(), search.budget, &mut ho_credit)
                != Some(false)
            {
                ctx_has_ho = true;
                break;
            }
        }
    }
    let fo_keep: Option<Vec<usize>> = if !leaf_has_ho && !ctx_has_ho {
        if search.fo_premise_keep.is_none() {
            let computed = if problem.premises.len() <= 2_048 {
                let taut_flags = search.tautology_premises.as_deref().unwrap_or(&[]);
                let mut keep = Vec::with_capacity(problem.premises.len());
                let mut complete = true;
                for (ix, p) in problem.premises.iter().enumerate() {
                    if taut_flags.get(ix).copied().unwrap_or(false) {
                        continue;
                    }
                    match crate::dag::term_is_higher_order(
                        ctx,
                        p.fact.term(),
                        search.budget,
                        &mut ho_credit,
                    ) {
                        Some(false) => keep.push(ix),
                        Some(true) => {}
                        None => {
                            complete = false;
                            break;
                        }
                    }
                }
                if complete {
                    Some((!keep.is_empty() && keep.len() < problem.premises.len()).then_some(keep))
                } else {
                    None
                }
            } else {
                Some(None)
            };
            if let Some(val) = computed {
                *search.fo_premise_keep = Some(val);
            }
        }
        search.fo_premise_keep.as_ref().and_then(|opt| opt.clone())
    } else {
        None
    };

    let leaf_needs_ho = !can_nest && (leaf_has_ho || ctx_has_ho);
    let sup_cap = if can_nest {
        let pct = if is_base { 15 } else { 20 };
        let hi = if is_base { 3_072 } else { 4_096 };
        crate::engines::percent(search.remaining(), pct)
            .min(hi)
            .min(search.remaining())
    } else if leaf_needs_ho {
        crate::engines::percent(search.remaining(), 70).min(search.remaining())
    } else if fo_keep.is_some() {
        // Reserve a small fallback slice for full-premise superposition in case an HO premise
        // is genuinely needed even on an FO-looking subgoal.
        crate::engines::percent(search.remaining(), 80).min(search.remaining())
    } else {
        search.remaining()
    };
    let mut last_err = IncompleteReason::Saturated;
    if sup_cap >= 256 {
        let force_t1 = sup_cap < 16_384;
        let res = if let Some(ref keep) = fo_keep {
            search.leaf_on_subset(
                &sub,
                keep,
                sup_cap,
                force_t1,
                crate::engines::superposition::run,
            )
        } else if force_t1 {
            search.leaf_tier1(&sub, sup_cap, crate::engines::superposition::run)
        } else {
            search.leaf(&sub, sup_cap, crate::engines::superposition::run)
        };
        match res {
            Ok(pf) => return Ok(pf),
            Err(e) if e.is_rejected() => return Err(e),
            Err(e) => last_err = e,
        }
    }
    search.ready()?;
    if !can_nest && fo_keep.is_some() && search.remaining() >= 512 {
        match search.leaf(
            &sub,
            search.remaining(),
            crate::engines::superposition::run,
        ) {
            Ok(pf) => return Ok(pf),
            Err(e) if e.is_rejected() => return Err(e),
            Err(e) => last_err = e,
        }
    }
    search.ready()?;
    if (can_nest || leaf_needs_ho) && search.remaining() >= 1_536 {
        match search.descend(problem, ctx, leaf_sc, depth.next_ind()) {
            Ok(pf) => return Ok(pf),
            Err(e) if e.is_rejected() => return Err(e),
            Err(e) => last_err = e,
        }
    }
    Err(last_err)
}

pub(in crate::engines) fn is_quantifier_free_term<G>(t: &CanonicalTerm<G>) -> bool {
    is_quantifier_free(t)
}

pub(in crate::engines) fn contains_subterm_at0<G: Clone + Eq>(
    haystack: &CanonicalTerm<G>,
    needle: &CanonicalTerm<G>,
) -> bool {
    contains_term(haystack, needle, 0)
}

pub(in crate::engines) fn count_term_occurrences<G: Clone + PartialEq>(
    root: &CanonicalTerm<G>,
    sub: &CanonicalTerm<G>,
) -> usize {
    count_subterm_occurrences(root, sub)
}

pub(in crate::engines) fn collect_set_subterms<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    root: &CanonicalTerm<G>,
    out: &mut BTreeSet<CanonicalTerm<G>>,
) {
    collect_small_set_terms(ctx, root, 0, out);
}

pub(in crate::engines) fn beta_norm_ind_term<G: Clone>(
    term: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
) -> Option<CanonicalTerm<G>> {
    beta_norm_checked(term, budget).or_else(|| beta_norm_checked_wide(term, budget))
}

pub(in crate::engines) fn term_size_le<G>(term: &CanonicalTerm<G>, limit: usize) -> bool {
    term_size_bounded(term, limit + 1) <= limit
}

pub(in crate::engines) fn schema_hyp_ref<G: Clone + Ord>(ctx: &ProofContext<G>, ix: usize) -> FactRef {
    hyp_ref(ctx, ix)
}

pub(in crate::engines) fn materialize_ind_fact<G: Clone + Ord>(
    fact: FactRef,
    ctx: &ProofContext<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    materialize_fact(fact, ctx, rec)
}

pub(in crate::engines) fn collect_schema_rec_positions<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    premises: &[crate::SolverPremise<'_, G>],
    schema: &InductionSchema<G>,
    budget: &mut BudgetTracker,
) -> BTreeSet<(G, usize)> {
    collect_recursive_positions(ctx, premises, &[], schema, budget)
}

pub(in crate::engines) fn score_ind_target_positions<G: Clone + Ord>(
    goal: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    rec_positions: &BTreeSet<(G, usize)>,
) -> usize {
    score_target_recursive_positions(goal, target, rec_positions)
}
