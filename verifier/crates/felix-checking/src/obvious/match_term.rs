//! Exact first-order rule compilation, extended rule projection (`RuleProjectionCursor`),
//! and complementary-polarity universal hint extraction (`UniversalHintCursor`)
//! (`Felix.Checking.Obvious.Match`).
//!
//! Notably, `compile_projected_rules` handles:
//! - Interleaved `∀` / `→` spines (`∀x. P(x) → ∀y. Q(x, y) → R(x, y)`),
//! - Conjunctive premises (`(P(x) ∧ R(x)) → S(x)`),
//! - **Conjunctions under universal quantifiers** (`∀x. ((P(x) ∧ R(x) → S(x)) ∧ (Q(x) ∧ R(x) → S(x)))`
//!   -> fixes `obvious-extended-rules.tex` `obvious_projected_cases`!),
//! - Bidirectional `Prop` equalities under universal quantifiers (`∀x. P(x) =_Prop Q(x)`
//!   -> forward rule `P(x) → Q(x)` and backward rule `Q(x) → P(x)`!).

use std::collections::{BTreeSet, HashSet};

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};

use crate::identity::GlobalId;
use crate::notion::formula_index::collect_outer_binder_slots;

use super::equality::EqualityState;
use super::search::{Catalogue, TermId};
use super::template::unshift_if_closed_under;

/// One proof elimination step reconstructing an instantiated rule application.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EliminationStep {
    Instantiate(usize),  // outer-first slot index
    ApplyPremise(usize), // index into `CompiledRule::raw_premises`
    /// `Imp(Or(l, r), c)` discharged from a proof of `l` (`left = true`) or `r` (`left = false`).
    ApplyPremiseDisj {
        premise_idx: usize,
        left: bool,
    },
    ConjLeft,
    ConjRight,
    /// `Eq(Prop, l, r)` projected to `l → r` (`true`) or `r → l` (`false`), applying premise `idx`.
    IffApply {
        forward: bool,
        premise_idx: usize,
    },
}

/// Flattened premise leaf matched against signed ground formulas in the tableau branch.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PremisePattern {
    /// Expected polarity in the branch (`true` = must be True; `false` = must be False, e.g. `¬P(x)`).
    pub positive: bool,
    /// Inner unnegated formula template under `arity` outer-first slots.
    pub formula: CanonicalTerm<GlobalId>,
    /// Outer rigid head key (for O(1) filtering against signed atoms).
    pub head: Option<RigidHead>,
    pub free_slots: BTreeSet<usize>,
}

/// First-order rigid symbol head (`Set^n -> Set | Prop`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum RigidHead {
    Global(GlobalId),
    Intrinsic(CoreIntrinsicTag),
    EqSet,
    EqProp,
    OpaqueInt(i128),
    AmbientBound(usize),
}

/// Extract rigid outer head of a formula/term template under `arity` bound rule slots.
pub fn rigid_head_of(term: &CanonicalTerm<GlobalId>, arity: usize) -> Option<RigidHead> {
    match term {
        CanonicalTerm::Eq(CoreType::Set, _, _) => Some(RigidHead::EqSet),
        CanonicalTerm::Eq(CoreType::Prop, _, _) => Some(RigidHead::EqProp),
        CanonicalTerm::OpaqueInteger(n) => Some(RigidHead::OpaqueInt(n.0)),
        _ => {
            let (head, _) = term.application_spine();
            match head {
                CanonicalTerm::Global(g) => Some(RigidHead::Global(*g)),
                CanonicalTerm::Intrinsic(tag) => Some(RigidHead::Intrinsic(*tag)),
                CanonicalTerm::Bound(ix) if *ix >= arity => {
                    Some(RigidHead::AmbientBound(*ix - arity))
                }
                _ => None,
            }
        }
    }
}

/// One compiled first-order rule projected from a `T(∀x. ...)` hypothesis or cited import.
#[derive(Clone, Debug)]
pub struct CompiledRule {
    pub binder_types: Vec<CoreType>,
    pub all_set_binders: bool,
    pub eliminations: Vec<EliminationStep>,
    /// Unsplit `Imp` / `Iff` antecedents shifted into full `binder_types.len()` scope.
    pub raw_premises: Vec<CanonicalTerm<GlobalId>>,
    /// Flattened conjunctive premise leaves for E-matching against branch assertions.
    pub premise_leaves: Vec<PremisePattern>,
    /// Resulting formula template under `binder_types.len()` scope (emitted as `True` when all premises hold!).
    pub result_template: CanonicalTerm<GlobalId>,
    /// Unnegated inner formula of `result_template`.
    pub result_inner: CanonicalTerm<GlobalId>,
    /// Optional `result_template` polarity/inner split (`UniversalDemand` / contrapositive trigger).
    pub result_head: Option<RigidHead>,
    pub result_positive: bool,
    /// True iff `premise_leaves` cover all `binder_types.len()` slots (pure E-matching rule, no blind guessing!).
    pub premises_cover_all: bool,
    /// True iff `premise_leaves` + `result_inner` cover all slots and `result_head.is_some()`
    /// (enables goal-directed complementary-polarity E-matching when premises leave slots unbound).
    pub goal_trigger: bool,
    /// Rigid compound `App` sides of an `Eq(_, lhs, rhs)` conclusion whose free slots together
    /// with `premise_leaves` cover all `arity` slots (mirrors Haskell `EndpointApplications`).
    pub endpoint_triggers: Vec<(RigidHead, CanonicalTerm<GlobalId>)>,
}

/// Complementary-polarity hint pattern extracted from a universal formula `∀x1..xk. body`
/// (`Obvious/Match.hs` `UniversalHint`: ordering suggestion, never a premise!).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UniversalHint {
    /// Polarity inside `body`; match against **complementary** (`!positive`) signed evidence in the branch!
    pub positive: bool,
    pub pattern: CanonicalTerm<GlobalId>,
    pub head: Option<RigidHead>,
    pub free_slots: BTreeSet<usize>,
}

/// Project a `True` universal formula (or conjunction of universals) into `CompiledRule`s
/// with `extended = true` (`RuleProjectionCursor` in `Obvious/Match.hs`), capping projected
/// rules per source at `max_rules` to prevent exponential blowup on huge nested conjunctions.
pub fn compile_projected_rules(
    root: &CanonicalTerm<GlobalId>,
    max_rules: usize,
) -> Vec<CompiledRule> {
    compile_projected_rules_inner(root, max_rules, false)
}

/// Like `compile_projected_rules`, also emitting intermediate unsplit `And(l, r)` conclusion
/// rules for focused backward chaining (`FocusedTheorem` directly discharging conjunctive goals
/// such as `exact struct` statements like `tower_history_system_is_system` in a single step!).
pub fn compile_projected_rules_with_unsplit(
    root: &CanonicalTerm<GlobalId>,
    max_rules: usize,
) -> Vec<CompiledRule> {
    compile_projected_rules_inner(root, max_rules, true)
}

fn compile_projected_rules_inner(
    root: &CanonicalTerm<GlobalId>,
    max_rules: usize,
    keep_unsplit_and: bool,
) -> Vec<CompiledRule> {
    struct Cont<'a> {
        binder_types: Vec<CoreType>,
        elims: Vec<EliminationStep>,
        raw_prems: Vec<(usize, CanonicalTerm<GlobalId>)>,
        cur: &'a CanonicalTerm<GlobalId>,
    }
    let mut work = vec![Cont {
        binder_types: Vec::new(),
        elims: Vec::new(),
        raw_prems: Vec::new(),
        cur: root,
    }];
    let mut out = Vec::new();
    // Deduplicate shared `Arc` conjunction/implication DAG subtrees at the same
    // `(ptr, binder_count, prem_count)` state and enforce a linear step cap so
    // quantifier-free `And` diamond DAGs never spin exponentially (`R14-G3-F8`).
    let mut seen: Option<HashSet<(usize, usize, usize, u64)>> = None;
    let mut steps = 0usize;
    let step_cap = max_rules.saturating_mul(256).max(1_024);
    while let Some(c) = work.pop() {
        if out.len() >= max_rules || steps >= step_cap {
            break;
        }
        steps += 1;
        if steps > 32 {
            // Include a hash of `ApplyPremise`/`ApplyPremiseDisj` choices so sibling
            // disjunctive premise projections are never deduplicated away (`R15-G3-P3-3`).
            let mut disj_sig: u64 = 0xcbf2_9ce4_8422_2325;
            for step in &c.elims {
                let tag: u64 = match step {
                    EliminationStep::ApplyPremise(_) => 1,
                    EliminationStep::ApplyPremiseDisj { left: true, .. } => 2,
                    EliminationStep::ApplyPremiseDisj { left: false, .. } => 3,
                    _ => continue,
                };
                disj_sig ^= tag;
                disj_sig = disj_sig.wrapping_mul(0x0100_0000_01b3);
            }
            let key = (
                c.cur as *const CanonicalTerm<GlobalId> as usize,
                c.binder_types.len(),
                c.raw_prems.len(),
                disj_sig,
            );
            if !seen.get_or_insert_with(HashSet::new).insert(key) {
                continue;
            }
        }
        match c.cur {
            CanonicalTerm::Forall(ty, body) => {
                let mut bts = c.binder_types;
                let slot = bts.len();
                bts.push(ty.clone());
                let mut elims = c.elims;
                elims.push(EliminationStep::Instantiate(slot));
                work.push(Cont {
                    binder_types: bts,
                    elims,
                    raw_prems: c.raw_prems,
                    cur: body.as_ref(),
                });
            }
            CanonicalTerm::Imp(prem, rhs) => {
                // Keep direct unsplit `Imp(prem, rhs)` AND, when `prem = Or(l, r)`, also project
                // the two disjunctive branches `l → rhs` and `r → rhs` (e.g. `finite_intersection`:
                // `(finite(A) ∨ finite(B)) → finite(A ∩ B)` in `finite_support_restriction`!).
                if let CanonicalTerm::Or(pl, pr) = prem.as_ref() {
                    if out.len() + work.len() + 2 < max_rules {
                        let mut r_prems = c.raw_prems.clone();
                        let r_idx = r_prems.len();
                        r_prems.push((c.binder_types.len(), pr.as_ref().clone()));
                        let mut r_elims = c.elims.clone();
                        r_elims.push(EliminationStep::ApplyPremiseDisj {
                            premise_idx: r_idx,
                            left: false,
                        });
                        work.push(Cont {
                            binder_types: c.binder_types.clone(),
                            elims: r_elims,
                            raw_prems: r_prems,
                            cur: rhs.as_ref(),
                        });

                        let mut l_prems = c.raw_prems.clone();
                        let l_idx = l_prems.len();
                        l_prems.push((c.binder_types.len(), pl.as_ref().clone()));
                        let mut l_elims = c.elims.clone();
                        l_elims.push(EliminationStep::ApplyPremiseDisj {
                            premise_idx: l_idx,
                            left: true,
                        });
                        work.push(Cont {
                            binder_types: c.binder_types.clone(),
                            elims: l_elims,
                            raw_prems: l_prems,
                            cur: rhs.as_ref(),
                        });
                    }
                }
                let mut raw_prems = c.raw_prems;
                let pidx = raw_prems.len();
                raw_prems.push((c.binder_types.len(), prem.as_ref().clone()));
                let mut elims = c.elims;
                elims.push(EliminationStep::ApplyPremise(pidx));
                work.push(Cont {
                    binder_types: c.binder_types,
                    elims,
                    raw_prems,
                    cur: rhs.as_ref(),
                });
            }
            CanonicalTerm::And(l, r) => {
                if keep_unsplit_and && !c.binder_types.is_empty() && out.len() < max_rules {
                    if let Some(cr) = finish_rule(
                        c.binder_types.clone(),
                        c.elims.clone(),
                        c.raw_prems.clone(),
                        CanonicalTerm::and(l.as_ref().clone(), r.as_ref().clone()),
                    ) {
                        out.push(cr);
                    }
                }
                // Extended rule projection: split conjunctions even INSIDE universal quantifiers
                // (`∀x. (A(x) ∧ B(x))` -> two sibling `CompiledRule`s)!
                let mut r_elims = c.elims.clone();
                r_elims.push(EliminationStep::ConjRight);
                work.push(Cont {
                    binder_types: c.binder_types.clone(),
                    elims: r_elims,
                    raw_prems: c.raw_prems.clone(),
                    cur: r.as_ref(),
                });
                let mut l_elims = c.elims;
                l_elims.push(EliminationStep::ConjLeft);
                work.push(Cont {
                    binder_types: c.binder_types,
                    elims: l_elims,
                    raw_prems: c.raw_prems,
                    cur: l.as_ref(),
                });
            }
            CanonicalTerm::Eq(CoreType::Prop, l, r) if !c.binder_types.is_empty() => {
                // Emit BOTH the bare `Eq(Prop, l, r)` equality rule (if it has premises) AND
                // bidirectional `l → r` / `r → l` projected implication rules!
                let depth = c.binder_types.len();
                let mut bwd_prems = c.raw_prems.clone();
                let bwd_idx = bwd_prems.len();
                bwd_prems.push((depth, r.as_ref().clone()));
                let mut bwd_elims = c.elims.clone();
                bwd_elims.push(EliminationStep::IffApply {
                    forward: false,
                    premise_idx: bwd_idx,
                });
                work.push(Cont {
                    binder_types: c.binder_types.clone(),
                    elims: bwd_elims,
                    raw_prems: bwd_prems,
                    cur: l.as_ref(),
                });

                let mut fwd_prems = c.raw_prems.clone();
                let fwd_idx = fwd_prems.len();
                fwd_prems.push((depth, l.as_ref().clone()));
                let mut fwd_elims = c.elims.clone();
                fwd_elims.push(EliminationStep::IffApply {
                    forward: true,
                    premise_idx: fwd_idx,
                });
                work.push(Cont {
                    binder_types: c.binder_types.clone(),
                    elims: fwd_elims,
                    raw_prems: fwd_prems,
                    cur: r.as_ref(),
                });

                // Also retain direct `Eq(Prop, l, r)` conclusion for `F(l = r)` / prop-eq goals.
                if let Some(cr) = finish_rule(
                    c.binder_types,
                    c.elims,
                    c.raw_prems,
                    CanonicalTerm::eq_term(CoreType::Prop, l.as_ref().clone(), r.as_ref().clone()),
                ) {
                    out.push(cr);
                }
            }
            leaf => {
                if !c.binder_types.is_empty() {
                    if let Some(cr) =
                        finish_rule(c.binder_types, c.elims, c.raw_prems, leaf.clone())
                    {
                        out.push(cr);
                    }
                }
            }
        }
    }
    out
}

fn finish_rule(
    binder_types: Vec<CoreType>,
    eliminations: Vec<EliminationStep>,
    raw_prems: Vec<(usize, CanonicalTerm<GlobalId>)>,
    result_template: CanonicalTerm<GlobalId>,
) -> Option<CompiledRule> {
    let arity = binder_types.len();
    let all_set_binders = binder_types.iter().all(|t| *t == CoreType::Set);
    let mut shifted_prems = Vec::with_capacity(raw_prems.len());
    let mut premise_leaves = Vec::new();
    let mut covered = BTreeSet::new();
    for (depth_at_step, prem) in raw_prems {
        let trailing = arity - depth_at_step;
        let shifted = if trailing == 0 {
            prem
        } else {
            felix_core::shift_canonical(trailing, 0, &prem)
        };
        collect_premise_leaves(&shifted, arity, &mut premise_leaves, &mut covered);
        shifted_prems.push(shifted);
    }
    let (result_positive, res_inner_ref) = strip_outer_not(&result_template);
    let result_inner = res_inner_ref.clone();
    let result_head = rigid_head_of(&result_inner, arity);
    let premises_cover_all = !premise_leaves.is_empty() && covered.len() == arity;
    let mut goal_trigger = false;
    let mut endpoint_triggers = Vec::new();
    if arity > 0 {
        if !premises_cover_all && result_head.is_some() {
            let mut res_slots = covered.clone();
            collect_outer_binder_slots(&result_inner, arity, &mut res_slots);
            if res_slots.len() == arity {
                goal_trigger = true;
            }
        }
        if result_positive {
            // Collect rigid `App` endpoint triggers for BOTH unit AND conditional `Eq(_, l, r)`
            // rules (`fst_eq`, `surreal_add_commutative`, `surreal_add_associative`, `id_apply`, ...),
            // so `refutation.rs` Sub-pass 1b matches actual branch applications in O(|apps|) instead
            // of truncating `17×17` / `17³` premise Cartesian products under `cap = 128`!
            if let CanonicalTerm::Eq(_, l, r) = &result_inner {
                for side in [l.as_ref(), r.as_ref()] {
                    if matches!(side, CanonicalTerm::App(_, _)) {
                        if let Some(rh) = rigid_head_of(side, arity) {
                            let mut s_slots = covered.clone();
                            collect_outer_binder_slots(side, arity, &mut s_slots);
                            if s_slots.len() == arity {
                                endpoint_triggers.push((rh, side.clone()));
                            }
                        }
                    }
                }
            } else if !premises_cover_all && shifted_prems.is_empty() {
                // Premise-free property lemmas whose conclusion contains a rigid compound `App`
                // argument covering all slots (e.g. `singleton_intro: ∀a. a ∈ {a}` triggered by
                // existing `{∅}`, `id_is_relation: ∀A. relation(id(A))` triggered by `id(A)`!).
                let (_, res_args) = result_inner.application_spine();
                for arg in res_args {
                    if matches!(arg, CanonicalTerm::App(_, _)) {
                        if let Some(rh) = rigid_head_of(arg, arity) {
                            let mut s_slots = BTreeSet::new();
                            collect_outer_binder_slots(arg, arity, &mut s_slots);
                            if s_slots.len() == arity {
                                endpoint_triggers.push((rh, arg.clone()));
                            }
                        }
                    }
                }
            }
        }
    }
    Some(CompiledRule {
        binder_types,
        all_set_binders,
        eliminations,
        raw_premises: shifted_prems,
        premise_leaves,
        result_template,
        result_inner,
        result_head,
        result_positive,
        premises_cover_all,
        goal_trigger,
        endpoint_triggers,
    })
}

fn strip_outer_not(term: &CanonicalTerm<GlobalId>) -> (bool, &CanonicalTerm<GlobalId>) {
    let mut pos = true;
    let mut cur = term;
    while let CanonicalTerm::Not(inner) = cur {
        pos = !pos;
        cur = inner.as_ref();
    }
    (pos, cur)
}

fn collect_premise_leaves(
    root: &CanonicalTerm<GlobalId>,
    arity: usize,
    out: &mut Vec<PremisePattern>,
    covered: &mut BTreeSet<usize>,
) {
    let mut stack = vec![root];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
            continue;
        }
        if let CanonicalTerm::And(l, r) = cur {
            stack.push(r.as_ref());
            stack.push(l.as_ref());
            continue;
        }
        let (positive, inner) = strip_outer_not(cur);
        let mut free_slots = BTreeSet::new();
        collect_outer_binder_slots(inner, arity, &mut free_slots);
        covered.extend(free_slots.iter().copied());
        out.push(PremisePattern {
            positive,
            formula: inner.clone(),
            head: rigid_head_of(inner, arity),
            free_slots,
        });
    }
}

/// Extract complementary-polarity leaf hints from an outer-`Set`-quantified formula
/// `∀x1..xk. body` (`Obvious/Match.hs` `UniversalHintCursor`).
///
/// Example: `∀x, y. (x ∈ P) ∨ (y ∈ Q)` produces:
/// - `UniversalHint { positive: true, pattern: x ∈ P, slots: {x} }` (matches `F(a ∈ P)` = `a ∉ P`!)
/// - `UniversalHint { positive: true, pattern: y ∈ Q, slots: {y} }` (matches `F(b ∈ Q)` = `b ∉ Q`!)
///
/// Thus with 64 irrelevant noise facts `c_i = c_i`, `a ∉ P` immediately hints `x := a`!
pub fn extract_universal_hints(
    root: &CanonicalTerm<GlobalId>,
    max_hints: usize,
) -> (usize, Vec<UniversalHint>) {
    let mut arity = 0usize;
    let mut cur = root;
    while let CanonicalTerm::Forall(CoreType::Set, body) = cur {
        arity += 1;
        cur = body.as_ref();
    }
    if arity == 0 {
        return (0, Vec::new());
    }
    let mut stack = vec![(true, cur)];
    let mut seen: HashSet<(bool, usize)> = HashSet::new();
    let mut hints = Vec::new();
    while let Some((pol, node)) = stack.pop() {
        if hints.len() >= max_hints {
            break;
        }
        if !seen.insert((pol, node as *const CanonicalTerm<GlobalId> as usize)) {
            continue;
        }
        match node {
            CanonicalTerm::Not(inner) => stack.push((!pol, inner.as_ref())),
            CanonicalTerm::And(l, r) | CanonicalTerm::Or(l, r) => {
                stack.push((pol, r.as_ref()));
                stack.push((pol, l.as_ref()));
            }
            CanonicalTerm::Imp(l, r) => {
                stack.push((pol, r.as_ref()));
                stack.push((!pol, l.as_ref()));
            }
            CanonicalTerm::Eq(CoreType::Prop, l, r) => {
                stack.push((pol, r.as_ref()));
                stack.push((!pol, l.as_ref()));
                stack.push((!pol, r.as_ref()));
                stack.push((pol, l.as_ref()));
            }
            CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _)
            | CanonicalTerm::Truth
            | CanonicalTerm::Falsum => {}
            atom => {
                let mut free_slots = BTreeSet::new();
                collect_outer_binder_slots(atom, arity, &mut free_slots);
                if !free_slots.is_empty() {
                    hints.push(UniversalHint {
                        positive: pol,
                        pattern: atom.clone(),
                        head: rigid_head_of(atom, arity),
                        free_slots,
                    });
                }
            }
        }
    }
    (arity, hints)
}

/// First-order E-matching of `pattern` (under `arity` outer-first slots) against ground `target`
/// modulo congruence-closure state `eq` over `catalogue` (capped fuel for guaranteed termination).
pub fn ematch_pattern<R: Copy + Eq>(
    pattern: &CanonicalTerm<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
    arity: usize,
    catalogue: &Catalogue,
    eq: &EqualityState<R>,
    subst: &mut [Option<TermId>],
    fuel: &mut usize,
) -> bool {
    ematch_inner(pattern, target, None, arity, catalogue, eq, subst, fuel)
}

/// Branch search already has the ID of the exact catalogue target. Retain it
/// down application spines to avoid structurally hashing the same term for
/// each attempted match. Missing child IDs still use the ordinary lookup.
pub(super) fn ematch_catalogued<R: Copy + Eq>(
    pattern: &CanonicalTerm<GlobalId>,
    target: TermId,
    arity: usize,
    catalogue: &Catalogue,
    eq: &EqualityState<R>,
    subst: &mut [Option<TermId>],
    fuel: &mut usize,
) -> bool {
    ematch_inner(
        pattern,
        &catalogue.term(target).term,
        Some(target),
        arity,
        catalogue,
        eq,
        subst,
        fuel,
    )
}

#[allow(clippy::too_many_arguments)]
fn ematch_inner<R: Copy + Eq>(
    pattern: &CanonicalTerm<GlobalId>,
    target: &CanonicalTerm<GlobalId>,
    target_id: Option<TermId>,
    arity: usize,
    catalogue: &Catalogue,
    eq: &EqualityState<R>,
    subst: &mut [Option<TermId>],
    fuel: &mut usize,
) -> bool {
    #[allow(clippy::too_many_arguments)]
    fn rec<R: Copy + Eq>(
        p: &CanonicalTerm<GlobalId>,
        t: &CanonicalTerm<GlobalId>,
        target_id: Option<TermId>,
        depth: usize,
        arity: usize,
        catalogue: &Catalogue,
        eq: &EqualityState<R>,
        subst: &mut [Option<TermId>],
        fuel: &mut usize,
    ) -> bool {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        match p {
            CanonicalTerm::Bound(ix) => {
                if *ix < depth {
                    return t == p;
                }
                let rel = *ix - depth;
                if rel < arity {
                    let slot = arity - 1 - rel;
                    let tid = if depth == 0 {
                        let Some(tid) = target_id.or_else(|| catalogue.lookup_term(t)) else {
                            return false;
                        };
                        tid
                    } else {
                        let Some(unshifted) = unshift_if_closed_under(depth, t) else {
                            return false;
                        };
                        let Some(tid) = catalogue.lookup_term(&unshifted) else {
                            return false;
                        };
                        tid
                    };
                    match subst[slot] {
                        Some(existing) => eq.are_equal(existing, tid),
                        None => {
                            subst[slot] = Some(tid);
                            true
                        }
                    }
                } else {
                    let expected = CanonicalTerm::Bound(*ix - arity);
                    if *t == expected {
                        return true;
                    }
                    if depth == 0 && eq.merge_epoch > 0 {
                        if let (Some(e_id), Some(t_id)) = (
                            catalogue.lookup_term(&expected),
                            target_id.or_else(|| catalogue.lookup_term(t)),
                        ) {
                            return eq.are_equal(e_id, t_id);
                        }
                    }
                    false
                }
            }
            CanonicalTerm::App(pf, pa) => {
                let saved = subst.to_vec();
                if let CanonicalTerm::App(tf, ta) = t {
                    let children = target_id.and_then(|id| catalogue.term(id).app);
                    if rec(
                        pf,
                        tf,
                        children.map(|c| c.0),
                        depth,
                        arity,
                        catalogue,
                        eq,
                        subst,
                        fuel,
                    ) && rec(
                        pa,
                        ta,
                        children.map(|c| c.1),
                        depth,
                        arity,
                        catalogue,
                        eq,
                        subst,
                        fuel,
                    ) {
                        return true;
                    }
                    subst.clone_from_slice(&saved);
                }
                if depth == 0 && eq.merge_epoch > 0 {
                    if let Some(tid) = target_id.or_else(|| catalogue.lookup_term(t)) {
                        for alt_id in eq.class_members(tid, 8).into_iter().skip(1) {
                            let alt_t = &catalogue.term(alt_id).term;
                            if let CanonicalTerm::App(tf, ta) = alt_t {
                                let children = catalogue.term(alt_id).app;
                                if rec(
                                    pf,
                                    tf,
                                    children.map(|c| c.0),
                                    0,
                                    arity,
                                    catalogue,
                                    eq,
                                    subst,
                                    fuel,
                                ) && rec(
                                    pa,
                                    ta,
                                    children.map(|c| c.1),
                                    0,
                                    arity,
                                    catalogue,
                                    eq,
                                    subst,
                                    fuel,
                                ) {
                                    return true;
                                }
                                subst.clone_from_slice(&saved);
                            }
                        }
                    }
                }
                false
            }
            CanonicalTerm::Not(pp) => {
                matches!(t, CanonicalTerm::Not(tp) if rec(pp, tp, None, depth, arity, catalogue, eq, subst, fuel))
            }
            CanonicalTerm::And(pl, pr) => {
                matches!(t, CanonicalTerm::And(tl, tr)
                    if rec(pl, tl, None, depth, arity, catalogue, eq, subst, fuel)
                    && rec(pr, tr, None, depth, arity, catalogue, eq, subst, fuel))
            }
            CanonicalTerm::Or(pl, pr) => {
                matches!(t, CanonicalTerm::Or(tl, tr)
                    if rec(pl, tl, None, depth, arity, catalogue, eq, subst, fuel)
                    && rec(pr, tr, None, depth, arity, catalogue, eq, subst, fuel))
            }
            CanonicalTerm::Imp(pl, pr) => {
                matches!(t, CanonicalTerm::Imp(tl, tr)
                    if rec(pl, tl, None, depth, arity, catalogue, eq, subst, fuel)
                    && rec(pr, tr, None, depth, arity, catalogue, eq, subst, fuel))
            }
            CanonicalTerm::Eq(pty, pl, pr) => {
                let CanonicalTerm::Eq(tty, tl, tr) = t else {
                    return false;
                };
                if pty != tty {
                    return false;
                }
                let saved = subst.to_vec();
                if rec(pl, tl, None, depth, arity, catalogue, eq, subst, fuel)
                    && rec(pr, tr, None, depth, arity, catalogue, eq, subst, fuel)
                {
                    return true;
                }
                // Equality is symmetric: also allow matching `(pl = pr)` against `(tr = tl)`!
                subst.clone_from_slice(&saved);
                rec(pl, tr, None, depth, arity, catalogue, eq, subst, fuel)
                    && rec(pr, tl, None, depth, arity, catalogue, eq, subst, fuel)
            }
            CanonicalTerm::Lam(pty, pb) => {
                matches!(t, CanonicalTerm::Lam(tty, tb)
                    if pty == tty && rec(pb, tb, None, depth + 1, arity, catalogue, eq, subst, fuel))
            }
            CanonicalTerm::Forall(pty, pb) => {
                matches!(t, CanonicalTerm::Forall(tty, tb)
                    if pty == tty && rec(pb, tb, None, depth + 1, arity, catalogue, eq, subst, fuel))
            }
            CanonicalTerm::Exists(pty, pb) => {
                matches!(t, CanonicalTerm::Exists(tty, tb)
                    if pty == tty && rec(pb, tb, None, depth + 1, arity, catalogue, eq, subst, fuel))
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_) => {
                if p == t {
                    return true;
                }
                if depth == 0 && eq.merge_epoch > 0 {
                    if let (Some(p_id), Some(t_id)) = (
                        catalogue.lookup_term(p),
                        target_id.or_else(|| catalogue.lookup_term(t)),
                    ) {
                        return eq.are_equal(p_id, t_id);
                    }
                }
                false
            }
            CanonicalTerm::LogicalSelect(_) | CanonicalTerm::Falsum | CanonicalTerm::Truth => {
                p == t
            }
        }
    }
    rec(
        pattern, target, target_id, 0, arity, catalogue, eq, subst, fuel,
    )
}
