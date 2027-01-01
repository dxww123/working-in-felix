//! Higher-order (TH0) reduction, lambda unfolding, β-normalization, and
//! trigger-guided higher-order universal instantiation engine.
//!
//! Every reduction step produces an exact `felix-kernel` proof transformation
//! (`conversion_proof`, `equality_congruence_application_proof`, `prove_subst_eq_in`,
//! `forall_elimination_proof`, and `Cut` lemma bindings), reducing TH0 obligations
//! (lambda definitions, `flx_sep`, `flx_repl`, `flx_sel_s`, curried higher-order
//! combinators, and polymorphic quantifiers) to pure first-order form before
//! delegating to `direct`, `congruence`, `prop_inst`, and `superposition`.
//!
//! Zero overhead on pure FOF problems: `has_ho_features` short-circuits in O(size).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ProofContext};

use super::patterns::extract_conj;
use super::patterns::substitution::{build_leibniz_pred, replace_subterm};
use crate::engines::{BudgetTracker, EngineResult};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use crate::{IncompleteReason, SolverProblem};

mod chains;
mod directed;
mod selection;

mod normalization;
mod occurrences;
use normalization::{
    beta_norm, beta_norm_checked, beta_norm_checked_church, beta_norm_checked_wide, has_beta_redex,
    has_free_bound,
};
mod terms;
#[cfg(test)]
mod tests;
mod transform;
use terms::{contains_term, term_size, term_size_bounded, unshift_canonical};
mod proof;
pub(in crate::engines) use proof::FactRef;
use proof::{
    hyp_ref, materialize_fact, prove_ho_instance, prove_ho_only_instance,
    prove_partial_ho_instance, unwind_wrappers, unwind_wrappers_guarded, HoWrapper,
};
mod definitions;
use definitions::{
    collect_def_occurrences, prove_unfold_eq, prove_unfold_eq_with_guards, try_extract_eq_def,
    EqDef,
};
mod triggers;
use triggers::{
    collect_used_env_vars, match_ho_pattern, match_trigger, try_extract_ho_axiom,
    try_extract_partial_ho_axiom, HoAxiom,
};
mod candidates;
use candidates::{
    collect_goal_pred_abstractions, collect_goal_rel_abstractions_with_guards,
    collect_ground_premise_guarded_preds, collect_small_set_terms, collect_typed_terms,
    infer_core_type_fast, push_ty_cand,
};
mod relevance;
use relevance::{compute_ho_sine_levels, compute_ho_sine_levels_with_seeds, fact_sine_level};
mod equations;
use equations::synthesize_eq_guided_witnesses;
mod boolean;
use boolean::{find_bool_case_split_atom, has_bool_ho_domain};
mod detachment;
mod equality;
mod guarded;
pub(in crate::engines) mod ho_der;
mod instantiate;
mod macros;
mod prepare;
mod projection;
mod quantified;
mod rules;
mod set_instances;
mod strip;
mod synthesis;
mod under_binders;
mod unfold;
mod witness_candidates;
use witness_candidates::gather;
mod search;
use search::{check, failure, Attempt, Depth, Search};
mod after_leaf;
mod before_leaf;
mod extensionality;
mod finish;
pub(in crate::engines) mod induction;
mod witness;

pub const ENGINE_NAME: &str = "ho_reduce";

const MAX_ROUNDS: usize = 8;
const MAX_STRIP_DEPTH: usize = 48;
const MAX_BETA_STEPS: usize = 512;
const MAX_UNFOLDS_PER_ROUND: usize = 24;
const MAX_HO_INSTANCES_TOTAL_T1: usize = 64;
const MAX_HO_INSTANCES_TOTAL_T2: usize = 128;
const MAX_HO_INSTANCES_PER_AXIOM: usize = 12;

#[inline]
fn max_ho_instances_total(budget: &BudgetTracker) -> usize {
    if budget.is_tier2() {
        MAX_HO_INSTANCES_TOTAL_T2
    } else {
        MAX_HO_INSTANCES_TOTAL_T1
    }
}
const MAX_SCAN_BINDER_DEPTH: usize = 6;
const MAX_EXT_DEPTH: usize = 6;
const MAX_BOOL_CASE_DEPTH: usize = 4;
const MAX_IND_DEPTH: usize = 2;

// ---------------------------------------------------------------------------
// Fast HO feature detection (O(size), including HO-typed Global constants!)
// ---------------------------------------------------------------------------

/// Returns `true` iff `ty` is a pure first-order type (`Set`, `Prop`, `Set -> ... -> Set`,
/// or `Set -> ... -> Prop`), and `false` if any argument position has a non-`Set` type
/// (e.g. `($i > $i) > $o`, `$o > $o`, `($i > $o) > $i`).
fn is_fo_type(mut ty: &CoreType) -> bool {
    while let CoreType::Arrow(dom, cod) = ty {
        if **dom != CoreType::Set {
            return false;
        }
        ty = cod.as_ref();
    }
    true
}

fn higher_order_node<G>(term: &CanonicalTerm<G>) -> bool {
    use CanonicalTerm::*;
    match term {
        Lam(..) => true,
        Forall(ty, _) | Exists(ty, _) => *ty != CoreType::Set,
        Eq(ty, ..) => !matches!(ty, CoreType::Set | CoreType::Prop),
        _ => false,
    }
}

fn term_has_ho_syntactic<G>(root: &CanonicalTerm<G>) -> bool {
    crate::dag::any([root], higher_order_node)
}

pub(crate) fn higher_order<G: Clone + Ord>(ctx: &ProofContext<G>, t: &CanonicalTerm<G>) -> bool {
    match t {
        CanonicalTerm::Global(g) => ctx
            .global_typing()
            .lookup(g)
            .is_some_and(|ty| !is_fo_type(&ty)),
        _ => higher_order_node(t),
    }
}

pub(crate) fn term_has_ho<G: Clone + Ord>(ctx: &ProofContext<G>, root: &CanonicalTerm<G>) -> bool {
    crate::dag::any([root], |t| higher_order(ctx, t))
}

/// Returns `true` iff `root` contains active non-`Set` higher-order constructs
/// (`Forall`/`Exists`/`Lam` over non-`Set`, or `Eq` over non-`Set`/`Prop`),
/// while allowing opaque `Set`-valued `HO_Global(..., λx:Set. ...)` terms that
/// `superposition` lowers natively in single-sorted `abs_fof` `SetTemplate` mode.
pub(crate) fn term_has_active_non_set_ho<G>(root: &CanonicalTerm<G>) -> bool {
    crate::dag::any([root], |t| match t {
        CanonicalTerm::Forall(ty, _)
        | CanonicalTerm::Exists(ty, _)
        | CanonicalTerm::Lam(ty, _) => *ty != CoreType::Set,
        CanonicalTerm::Eq(ty, ..) => !matches!(ty, CoreType::Set | CoreType::Prop),
        _ => false,
    })
}

/// Returns `true` iff `root` contains an active HO construct OR a β-redex (`(λ...) @ arg`).
pub(crate) fn term_has_active_ho_or_beta<G>(root: &CanonicalTerm<G>) -> bool {
    crate::dag::any([root], |t| match t {
        CanonicalTerm::Forall(ty, _)
        | CanonicalTerm::Exists(ty, _)
        | CanonicalTerm::Lam(ty, _) => *ty != CoreType::Set,
        CanonicalTerm::Eq(ty, ..) => !matches!(ty, CoreType::Set | CoreType::Prop),
        CanonicalTerm::App(f, _) => matches!(f.as_ref(), CanonicalTerm::Lam(..)),
        _ => false,
    })
}

pub(crate) fn has_set_der_premise<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    tier3: bool,
) -> bool {
    problem
        .premises
        .iter()
        .any(|p| ho_der::has_set_der_candidate(p.fact.term(), tier3))
}

fn has_ho_quantifier<G>(root: &CanonicalTerm<G>) -> bool {
    crate::dag::any(
        [root],
        |t| matches!(t, CanonicalTerm::Forall(ty, _) | CanonicalTerm::Exists(ty, _) if *ty != CoreType::Set),
    )
}

/// Purely syntactic detector for guarded higher-order extensionality congruence axioms
/// emitted by monomorphization/guard encoders (both prenex and interleaved `Forall`/`Imp`):
/// `∀x_1..x_m. guards => (∀e_1..e_r:Set. guards => u@e_1..e_r =/⇔ v@e_1..e_r) => H@a_1..a_n =/⇔ H@b_1..b_n`
/// where `H@a_1..a_n` and `H@b_1..b_n` share a rigid head, use only outer bound variables,
/// and differ in exactly one Arrow-typed argument pair `(u, v)`.
pub(crate) fn is_guarded_ho_cong_axiom<G: Eq>(formula: &CanonicalTerm<G>) -> bool {
    let mut binder_tys: Vec<&CoreType> = Vec::new();
    let mut ants: Vec<(&CanonicalTerm<G>, usize)> = Vec::new();
    let mut cur = formula;
    let mut steps = 0usize;
    while steps < 80 {
        steps += 1;
        match cur {
            CanonicalTerm::Forall(ty, body) => {
                if binder_tys.len() >= 32 {
                    return false;
                }
                binder_tys.push(ty);
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(ant, rest) => {
                if ants.len() >= 48 {
                    return false;
                }
                ants.push((ant.as_ref(), binder_tys.len()));
                cur = rest.as_ref();
            }
            _ => break,
        }
    }
    let m = binder_tys.len();
    if m < 2
        || ants.is_empty()
        || !binder_tys.iter().any(|ty| matches!(ty, CoreType::Arrow(_, _)))
    {
        return false;
    }
    let CanonicalTerm::Eq(eq_ty, lhs, rhs) = cur else {
        return false;
    };
    if !matches!(eq_ty, CoreType::Set | CoreType::Prop) {
        return false;
    }
    if !matches!(lhs.as_ref(), CanonicalTerm::App(_, _))
        || !matches!(rhs.as_ref(), CanonicalTerm::App(_, _))
    {
        return false;
    }
    let (lh, largs) = lhs.application_spine();
    let (rh, rargs) = rhs.application_spine();
    if !matches!(lh, CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_))
        || lh != rh
        || largs.len() != rargs.len()
        || largs.is_empty()
    {
        return false;
    }
    let mut diff_pair: Option<(usize, usize)> = None;
    for (a, b) in largs.iter().zip(rargs.iter()) {
        let (CanonicalTerm::Bound(ia), CanonicalTerm::Bound(ib)) = (a, b) else {
            return false;
        };
        if *ia >= m || *ib >= m {
            return false;
        }
        if ia != ib {
            if diff_pair.is_some() {
                return false;
            }
            diff_pair = Some((*ia, *ib));
        }
    }
    let Some((u, v)) = diff_pair else {
        return false;
    };
    let u_slot = m - 1 - u;
    let v_slot = m - 1 - v;
    let u_ty = binder_tys[u_slot];
    let v_ty = binder_tys[v_slot];
    if u_ty != v_ty || !matches!(u_ty, CoreType::Arrow(_, _)) {
        return false;
    }
    // Confirm at least one antecedent is a pointwise extensionality condition comparing `u` and `v`.
    for (ant, k_at_ant) in ants {
        if u_slot >= k_at_ant || v_slot >= k_at_ant {
            continue;
        }
        let mut ac = ant;
        let mut d = 0usize;
        let mut asteps = 0usize;
        while asteps < 16 {
            asteps += 1;
            match ac {
                CanonicalTerm::Forall(CoreType::Set, body) if d < 8 => {
                    d += 1;
                    ac = body.as_ref();
                }
                CanonicalTerm::Imp(_, rest) => {
                    ac = rest.as_ref();
                }
                _ => break,
            }
        }
        if d == 0 {
            continue;
        }
        if let CanonicalTerm::Eq(CoreType::Set | CoreType::Prop, el, er) = ac {
            if !matches!(el.as_ref(), CanonicalTerm::App(_, _))
                || !matches!(er.as_ref(), CanonicalTerm::App(_, _))
            {
                continue;
            }
            let (elh, elargs) = el.application_spine();
            let (erh, erargs) = er.application_spine();
            if elargs.is_empty() || elargs.len() != erargs.len() {
                continue;
            }
            let (CanonicalTerm::Bound(hu), CanonicalTerm::Bound(hv)) = (elh, erh) else {
                continue;
            };
            let target_u = (k_at_ant - 1 - u_slot) + d;
            let target_v = (k_at_ant - 1 - v_slot) + d;
            if !((*hu == target_u && *hv == target_v) || (*hu == target_v && *hv == target_u)) {
                continue;
            }
            if elargs.iter().zip(erargs.iter()).all(|(ea, eb)| {
                matches!((ea, eb), (CanonicalTerm::Bound(ja), CanonicalTerm::Bound(jb)) if *ja < d && ja == jb)
            }) {
                return true;
            }
        }
    }
    false
}

/// Scan the union of the actual premise, hypothesis and goal graphs.
pub fn has_ho_features<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    problem.ctx.types().iter().any(|ty| *ty != CoreType::Set)
        || crate::dag::any(crate::dag::roots(problem), |t| higher_order(problem.ctx, t))
}

/// Priority-preserving typed candidate table (replaces `BTreeSet` to prevent lex eviction
/// of goal/relevant symbols by distractor definitions `df_0..df_99`!).
type TyCandMap<G> = BTreeMap<CoreType, Vec<CanonicalTerm<G>>>;

struct Reduction<G> {
    work_ctx: ProofContext<G>,
    work_goal: ScopedCheckedCore<G>,
    wrappers: Vec<HoWrapper<G>>,
    known_hyps: BTreeSet<CanonicalTerm<G>>,
    unfolded_terms: BTreeSet<CanonicalTerm<G>>,
    unfolded_eqs: BTreeMap<CanonicalTerm<G>, (FactRef, CanonicalTerm<G>)>,
    bound_rewrites: BTreeSet<(FactRef, FactRef, usize, CanonicalTerm<G>)>,
    rewritten_facts: BTreeSet<(FactRef, CanonicalTerm<G>)>,
    derived_instances: BTreeSet<CanonicalTerm<G>>,
    tried_ho_insts: BTreeMap<FactRef, BTreeSet<(usize, Vec<CanonicalTerm<G>>)>>,
    tried_interleaved: BTreeMap<FactRef, BTreeSet<Vec<CanonicalTerm<G>>>>,
    unpacked_ex_hyps: BTreeSet<usize>,
    unpacked_and_hyps: BTreeSet<usize>,
    unpacked_ex_premises: BTreeSet<usize>,
    ho_der_done: BTreeSet<FactRef>,
    ho_der_superseded: BTreeSet<FactRef>,
    set_der_done: BTreeSet<FactRef>,
    shadowed_premises: BTreeSet<usize>,
    instantiated_ho_premises: BTreeSet<usize>,
    goal_unfolded: bool,
    total_ho_instances: usize,
    set_def_insts: usize,
    strip_depth: usize,
    eliminated_church_disj: bool,
    failed_beta: BTreeSet<CanonicalTerm<G>>,
    progress: bool,
    ever_progressed: bool,
    pure_macro_unfolded: bool,
    unfolds_this_round: usize,
    clean_ind_tried_goal: Option<CanonicalTerm<G>>,
}

struct Round<G> {
    embedded_premises: Vec<CanonicalTerm<G>>,
    prem_levels: Vec<u8>,
    has_sine_filter: bool,
    shadowed_premises: BTreeSet<usize>,
    defs: Vec<EqDef<G>>,
    pure_macro_sources: BTreeSet<FactRef>,
}
impl<G> Round<G> {
    fn is_connected(&self, src: FactRef) -> bool {
        if let FactRef::Premise(ix) = src {
            if self.shadowed_premises.contains(&ix) {
                return false;
            }
        }
        !self.has_sine_filter || fact_sine_level(src, &self.prem_levels) < 255
    }
}

struct Rules<G> {
    ho_axioms: Vec<HoAxiom<G>>,
    guarded_facts: Vec<GuardedHoFact<G>>,
    interleaved_ho: Vec<InterleavedHoAxiom<G>>,
    ho_arg_cong_cands: Vec<HoArgCongCand<G>>,
}
struct Candidates<G> {
    #[cfg(feature = "guidance")]
    advised_preds: BTreeMap<CoreType, Vec<CanonicalTerm<G>>>,
    goal_pred_lams: Vec<CanonicalTerm<G>>,
    ground_guarded_pred_lams: Vec<CanonicalTerm<G>>,
    gen_ind_lams: Vec<CanonicalTerm<G>>,
    exhaustion_lams: Vec<CanonicalTerm<G>>,
    neg_pred_lams: Vec<CanonicalTerm<G>>,
    goal_rel_lams: Vec<CanonicalTerm<G>>,
    by_ty: TyCandMap<G>,
    set_to_prop_ty: CoreType,
    set_set_prop_ty: CoreType,
    local_formula_count: usize,
    scan_formulas: Vec<CanonicalTerm<G>>,
    sorted_prem_ixs: Vec<(u8, usize)>,
}
struct GuardedHoFact<G> {
    source: FactRef,
    has_set_binder: bool,
    cond: CanonicalTerm<G>,
    prefix_types: Vec<CoreType>,
}
#[derive(Clone, Debug)]
enum InterleavedStep {
    Forall(CoreType),
    Imp,
}
struct InterleavedHoAxiom<G> {
    source: FactRef,
    outer_sets: usize,
    steps: Vec<InterleavedStep>,
    prefix_types: Vec<CoreType>,
    triggers: Vec<CanonicalTerm<G>>,
}
// Collect `HO-ArgCong` candidates: `∀z_1..z_m:Set. lhs =_{A_1->...->A_k->B} rhs`
// (`0 <= m <= 1`, `1 <= k <= 3`, `B ∈ {Set, Prop}`) where at least one `A_j` is `Arrow`
// (skipped by pure FO `Step 2e: ArgCong`). Examples include `QUA004/005/008/012`.
struct HoArgCongCand<G> {
    level: u8,
    src: FactRef,
    outer_set_count: usize,
    arg_tys: Vec<CoreType>,
    ret_ty: CoreType,
    lhs: CanonicalTerm<G>,
    rhs: CanonicalTerm<G>,
}
// ---------------------------------------------------------------------------
// Main TH0 reduction + delegation entry point
// ---------------------------------------------------------------------------

/// Reduce a higher-order (TH0) problem via kernel-verified ND stripping,
/// lambda/HO definition unfolding, β-normalization, and HO universal instantiation,
/// then dispatch to the standard solver pipeline (`direct -> congruence -> prop_inst -> superposition`).
pub fn run<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    run_with_front(problem, budget, reconstructor, false)
}

/// Entry point invoked by the scheduler after `front()` (`direct`/`congruence`/`prop_inst`)
/// already ran on this exact root problem, skipping duplicate front-end passes on no-op rounds.
pub(crate) fn run_after_front<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
) -> EngineResult<G> {
    run_with_front(problem, budget, reconstructor, true)
}

fn run_with_front<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    reconstructor: &mut ProofReconstructor<'_, G>,
    front_already_ran: bool,
) -> EngineResult<G> {
    let before = budget.remaining_work();
    let mut clauses_generated = 0;
    let mut tautology_premises = None;
    let mut has_premise_ind_schema = None;
    let mut fo_premise_keep = None;
    let mut search = Search {
        budget,
        rec: reconstructor,
        clauses: &mut clauses_generated,
        tautology_premises: &mut tautology_premises,
        has_premise_ind_schema: &mut has_premise_ind_schema,
        fo_premise_keep: &mut fo_premise_keep,
        front_already_ran,
    };
    let result = search.attempt(before, |s| {
        // Preserve the constant-work direct path when called as a standalone
        // engine, even if there is no allowance for a preprocessing pass.
        if !front_already_ran {
            if let Ok(proof) = s.leaf(problem, 1, crate::engines::direct::run) {
                return Ok(proof);
            }
        }
        s.ready()?;
        let scan = reserve_scan(problem, s.budget)?;
        if let Some(cap) = scan.first_order_probe(s.remaining(), s.budget.is_tier2()) {
            match s.leaf(problem, cap, crate::engines::superposition::run) {
                Ok(proof) => return Ok(proof),
                Err(why) if why.is_rejected() => return Err(why),
                Err(_) => s.ready()?,
            }
        }
        if matches!(problem.goal.term(), CanonicalTerm::Eq(CoreType::Set, ..)) {
            // A guarded reduction may need congruence for both its guard
            // and the result. Leave short leaf budgets to the usual search.
            let cap = (s.remaining() / 4).min(4096);
            if cap >= 1024 {
                if let Some(pf) = s.alternative(cap, |branch| {
                    super::goal_split::try_evaluate(problem, branch.budget, branch.rec)
                        .ok_or(IncompleteReason::Saturated)
                })? {
                    return s.target(problem, pf);
                }
            }
        }
        let cap = (s.remaining() / 10).min(1024);
        let fast = s.attempt(cap, |branch| {
            if let Some(proof) = directed::try_prove(problem, branch.budget, branch.rec) {
                return Ok(proof);
            }
            branch.ready()?;
            chains::try_prove(problem, branch.budget, branch.rec).ok_or(IncompleteReason::Saturated)
        });
        let proof = match fast {
            Ok(proof) => proof,
            Err(reason) if reason.is_rejected() => return Err(reason),
            Err(_) => run_inner(problem, Depth::default(), s)?,
        };
        s.target(problem, proof)
    });
    let work_used = before - budget.remaining_work();
    match result {
        Ok(proof) => EngineResult::Proved {
            proof,
            work_used,
            clauses_generated,
        },
        Err(reason) => EngineResult::Incomplete {
            reason,
            work_used,
            clauses_generated,
        },
    }
}

fn leaf_reserve(allowance: usize) -> usize {
    // Cap Tier-2/Tier-3 HO preprocessing rounds so `ho_reduce` never burns hundreds of
    // thousands of kernel-proof-building work units before reaching `finish` (`superposition`).
    // Equals `allowance.div_ceil(3)` for all budgets up to `18_432` (including default `16_384`),
    // while giving Tier-2/3 (`allowance >= 65_536`) up to `18_432` preleaf work so high-arity
    // HO-DER / Miller-matching schemas complete cleanly without starving leaf search.
    let cap = if allowance >= 65_536 { 18_432 } else { 12_288 };
    let max_preleaf = (allowance.saturating_mul(2) / 3).min(cap);
    allowance.saturating_sub(max_preleaf)
}

struct Scan {
    higher_order_goal: bool,
    work: usize,
}

impl Scan {
    /// Higher-order context does not force a higher-order proof. Relevance
    /// and definition discovery each scan the graph on a normal round. If
    /// even these two passes across the planned rounds compete with the
    /// leaf reserve, first try the unexpanded problem. Charge the trial
    /// normally, leaving at least half the allowance for the HO path.
    fn first_order_probe(&self, remaining: usize, tier2: bool) -> Option<usize> {
        if self.higher_order_goal || tier2 {
            return None;
        }
        let projected = self.work.saturating_mul(2 * MAX_ROUNDS);
        let cap = projected.min(remaining / 2);
        let threshold = (remaining.saturating_sub(leaf_reserve(remaining)) / 2).max(1);
        (cap > 0 && projected >= threshold).then_some(cap)
    }
}

/// Charge before collecting any per-problem tables. An address has a
/// different meaning under different numbers of enclosing binders.
fn reserve_scan<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
) -> Result<Scan, IncompleteReason> {
    let before = budget.remaining_work();
    let mut credit = 0;
    let mut higher_order_goal = false;
    for root in crate::dag::roots(p) {
        let goal = std::ptr::eq(root, p.goal.term());
        crate::dag::scoped(root, 0, |term, _| {
            budget.prepay(1, &mut credit).then_some(())?;
            if goal && !higher_order_goal {
                higher_order_goal = higher_order(p.ctx, term);
            }
            Some(())
        })
        .ok_or(IncompleteReason::BudgetExhausted)?;
    }
    Ok(Scan {
        higher_order_goal,
        work: before - budget.remaining_work(),
    })
}

fn run_inner<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    depth: Depth,
    search: &mut Search<'_, '_, G>,
) -> Attempt<G> {
    search.ready()?;
    let ext_depth = depth.ext;
    let ex_depth = depth.witness;
    let mut state = Reduction::new(problem);

    // Completing a reduction round does not discharge the obligation.
    // Use the measured cost of the most recent round to decide if another
    // one is affordable while retaining a share for leaf proof search.
    let mut leaf_reserve = if depth.ind > 0 {
        search
            .remaining()
            .saturating_sub((search.remaining() / 10).min(512))
    } else {
        leaf_reserve(search.remaining())
    };
    let mut previous_round = None::<usize>;
    let mut round_count = 0;
    let mut macro_bonus_rounds = 0;
    let base_max_rounds = if depth.ind > 0 { 2 } else { MAX_ROUNDS };
    while search.budget.profile != crate::engines::SearchProfile::Leaf
        && round_count < base_max_rounds + macro_bonus_rounds
    {
        search.ready()?;
        let start = search.remaining();
        let last_cost = previous_round.replace(start).map_or(0, |old| old - start);
        round_count += 1;
        state.progress = false;
        state.pure_macro_unfolded = false;
        state.unfolds_this_round = 0;
        state.strip(problem, ext_depth, search.budget);
        if state.progress || !state.wrappers.is_empty() {
            state.ever_progressed = true;
        }
        // Stripping a nested obligation can expose a local assumption.
        // Pay for a table probe before any whole-context expansion.
        if !search.budget.consume_work(1) {
            return Err(IncompleteReason::BudgetExhausted);
        }
        if state.known_hyps.contains(state.work_goal.term()) {
            let child = SolverProblem {
                ctx: &state.work_ctx,
                goal: &state.work_goal,
                ..*problem
            };
            match search.leaf(&child, search.remaining(), crate::engines::direct::run) {
                Ok(proof) => {
                    return unwind_wrappers(proof, state.wrappers, search.rec).map_err(failure)
                }
                Err(why) if why.is_rejected() => return Err(why),
                Err(_) => search.ready()?,
            }
        }
        let preleaf_slack = search.remaining().saturating_sub(leaf_reserve);
        let round_opt = if preleaf_slack == 0 || last_cost > preleaf_slack {
            None
        } else {
            let mut sub_budget = search.budget.with_work_cap(preleaf_slack);
            let allowance = sub_budget.remaining_work();
            let res = {
                let mut sub_search = Search {
                    budget: &mut sub_budget,
                    rec: search.rec,
                    clauses: search.clauses,
                    tautology_premises: search.tautology_premises,
                    has_premise_ind_schema: search.has_premise_ind_schema,
                    fo_premise_keep: search.fo_premise_keep,
                    front_already_ran: search.front_already_ran,
                };
                state.reduce_round(problem, &mut sub_search)
            };
            search.budget.settle(allowance, &sub_budget);
            match res {
                Ok(r) => Some(r),
                Err(IncompleteReason::BudgetExhausted) if search.remaining() > 0 => None,
                Err(e) => return Err(e),
            }
        };
        if state.progress || !state.wrappers.is_empty() {
            state.ever_progressed = true;
        }
        if state.pure_macro_unfolded && macro_bonus_rounds < 8 {
            macro_bonus_rounds += 1;
        }

        if round_opt.is_some() && state.needs_strip(ext_depth, search.budget.is_tier2()) {
            continue;
        }

        // Discharge an unfolded choice goal directly before enumerating possible
        // higher-order arguments. The choice law must itself be an available fact.
        if let Some(ref round) = round_opt {
            let sel_slack = if matches!(
                search.budget.profile,
                crate::engines::SearchProfile::Ground | crate::engines::SearchProfile::Opaque
            ) {
                0
            } else {
                search.remaining().saturating_sub(leaf_reserve).min(512)
            };
            if sel_slack > 0 {
                let mut sub_budget = search.budget.with_work_cap(sel_slack);
                let allowance = sub_budget.remaining_work();
                let sel_res = selection::try_prove_filtered(
                    &state.work_ctx,
                    &state.work_goal,
                    &round.embedded_premises,
                    &round.shadowed_premises,
                    search.rec,
                    &mut sub_budget,
                );
                search.budget.settle(allowance, &sub_budget);
                if let Some((proof, mut trial)) = sel_res {
                    let result =
                        unwind_wrappers(proof, state.wrappers, &mut trial).map_err(failure)?;
                    *search.rec = trial;
                    return Ok(result);
                }
            }
        }

        // Tier-2/3 backward goal-directed structural induction on the pristine post-strip /
        // post-unfold `work_ctx` BEFORE `generate_instances` adds HO `CutLemma` bloat!
        // Also runs at `depth.ind > 0` even if `reduce_round` exceeded `preleaf_slack` on a
        // wide theory (so nested induction is never silently skipped!).
        let clean_min_reserve = if depth.ind > 0 { 1_536 } else { 4_096 };
        if search.budget.is_tier2()
            && depth.ind < MAX_IND_DEPTH
            && !state.pure_macro_unfolded
            && state.total_ho_instances == 0
            && state.clean_ind_tried_goal.is_none()
            && (round_opt.is_some() || depth.ind > 0)
            && leaf_reserve >= clean_min_reserve
        {
            let schemas = state.collect_induction_schemas(problem, search);
            if !schemas.is_empty() {
                state.clean_ind_tried_goal = Some(state.work_goal.term().clone());
                let before_clean = search.remaining();
                if depth.ind == 0 {
                    let fast_sup_cap = crate::engines::share(leaf_reserve, 1, 10)
                        .min(4_096)
                        .min(leaf_reserve);
                    if fast_sup_cap >= 512 {
                        let child = SolverProblem {
                            ctx: &state.work_ctx,
                            goal: &state.work_goal,
                            ..*problem
                        };
                        match search.leaf_tier1(
                            &child,
                            fast_sup_cap,
                            crate::engines::superposition::run,
                        ) {
                            Ok(proof) => {
                                return unwind_wrappers(proof, state.wrappers, search.rec)
                                    .map_err(failure);
                            }
                            Err(why) if why.is_rejected() => return Err(why),
                            Err(_) => search.ready()?,
                        }
                    }
                }
                let spent_probe = before_clean.saturating_sub(search.remaining());
                leaf_reserve = leaf_reserve.saturating_sub(spent_probe);
                let ind_pct = if depth.ind > 0 { 92 } else { 60 };
                let ind_hi = if search.budget.is_tier3() {
                    131_072
                } else {
                    65_536
                };
                let ind_min = if depth.ind > 0 { 1_536 } else { 3_072 };
                let ind_cap = crate::engines::percent(leaf_reserve, ind_pct)
                    .min(ind_hi)
                    .min(leaf_reserve);
                if ind_cap >= ind_min {
                    if let Some(proof) = state.try_backward_induction_with_schemas(
                        problem,
                        &schemas,
                        depth,
                        ind_cap,
                        search,
                    )? {
                        return unwind_wrappers(proof, state.wrappers, search.rec).map_err(failure);
                    }
                }
                let total_clean_spent = before_clean.saturating_sub(search.remaining());
                leaf_reserve = before_clean
                    .saturating_sub(total_clean_spent)
                    .min(leaf_reserve.saturating_sub(total_clean_spent.saturating_sub(spent_probe)));
                if let Some(prev) = previous_round.as_mut() {
                    *prev = prev.saturating_sub(total_clean_spent);
                }
                search.ready()?;
            }
        }

        let Some(round) = round_opt else {
            break;
        };

        search.ready()?;
        let inst_slack = search.remaining().saturating_sub(leaf_reserve);
        if inst_slack == 0 {
            break;
        }
        let at_quota = {
            let mut sub_budget = search.budget.with_work_cap(inst_slack);
            let allowance = sub_budget.remaining_work();
            let res = {
                let mut sub_search = Search {
                    budget: &mut sub_budget,
                    rec: search.rec,
                    clauses: search.clauses,
                    tautology_premises: search.tautology_premises,
                    has_premise_ind_schema: search.has_premise_ind_schema,
                    fo_premise_keep: search.fo_premise_keep,
                    front_already_ran: search.front_already_ran,
                };
                state.generate_instances(&round, ex_depth, &mut sub_search)
            };
            search.budget.settle(allowance, &sub_budget);
            match res {
                Ok(q) => q,
                Err(IncompleteReason::BudgetExhausted) if search.remaining() > 0 => break,
                Err(e) => return Err(e),
            }
        };
        if state.progress || !state.wrappers.is_empty() {
            state.ever_progressed = true;
        }
        // When one universal fills its instance quota, try to close this
        // layer before feeding its consequences back into the same rules.
        // Tier two retains the full fixed-point search, as do nested goals
        // that cannot independently request a second tier.
        let first_layer = at_quota && !search.budget.is_tier2() && depth.is_root();
        if !state.progress || first_layer {
            break;
        }
        // In Tier-2/3, probe `superposition` on the clean Round-1 / Round-2 context BEFORE later
        // rounds compound recursive HO axioms (e.g. `f - (g - (f - g))` or dozens of auxiliary
        // induction instances) and bloat the clause set! Bill this probe strictly against
        // `leaf_reserve` (not `preleaf_slack` or `last_cost`) so multi-round HO chains keep
        // their full preprocessing allowance.
        if search.budget.is_tier2()
            && depth.is_root()
            && (round_count == 1 || round_count == 2)
            && state.total_ho_instances > 0
        {
            let probe_cap = if round_count == 1 {
                crate::engines::share(leaf_reserve, 1, 8)
                    .min(24_576)
                    .min(leaf_reserve)
            } else {
                crate::engines::share(leaf_reserve, 1, 10)
                    .min(12_288)
                    .min(leaf_reserve)
            };
            if probe_cap >= 1_024 {
                let child = SolverProblem {
                    ctx: &state.work_ctx,
                    goal: &state.work_goal,
                    ..*problem
                };
                let before_probe = search.remaining();
                let pre_probe_nodes = search.rec.proof_nodes();
                let probe_res = if let Some(fo_keep) = state.abs_fof_premise_subset(problem) {
                    let fo_cap = crate::engines::percent(probe_cap, 60).max(512).min(probe_cap);
                    let mut res = search.leaf_on_subset(
                        &child,
                        &fo_keep,
                        fo_cap,
                        false,
                        crate::engines::superposition::run,
                    );
                    if !matches!(res, Ok(_) | Err(IncompleteReason::Rejected(_))) {
                        let rem_probe =
                            probe_cap.saturating_sub(before_probe.saturating_sub(search.remaining()));
                        if rem_probe >= 512 && search.remaining() >= 512 {
                            res = search.leaf(
                                &child,
                                rem_probe.min(search.remaining()),
                                crate::engines::superposition::run,
                            );
                        }
                    }
                    res
                } else {
                    search.leaf(&child, probe_cap, crate::engines::superposition::run)
                };
                let probe_spent = before_probe.saturating_sub(search.remaining());
                leaf_reserve = leaf_reserve.saturating_sub(probe_spent);
                if let Some(prev) = previous_round.as_mut() {
                    *prev = prev.saturating_sub(probe_spent);
                }
                match probe_res {
                    Ok(proof) => {
                        return unwind_wrappers_guarded(
                            proof,
                            state.wrappers,
                            Some(pre_probe_nodes),
                            search.rec,
                        )
                        .map_err(failure);
                    }
                    Err(why) if why.is_rejected() => return Err(why),
                    Err(_) => search.ready()?,
                }
            }
        }
    }
    search.ready()?;
    let pre_finish_nodes = search.rec.proof_nodes();
    let proof = state.finish(problem, depth, search)?;
    unwind_wrappers_guarded(proof, state.wrappers, Some(pre_finish_nodes), search.rec)
        .map_err(failure)
}

impl<G: Clone + Ord> Reduction<G> {
    fn new(problem: &SolverProblem<'_, G>) -> Self {
        Self {
            work_ctx: problem.ctx.clone(),
            work_goal: problem.goal.clone(),
            wrappers: Default::default(),
            known_hyps: problem
                .ctx
                .hypotheses()
                .iter()
                .map(|h| h.term().clone())
                .collect(),
            unfolded_terms: Default::default(),
            unfolded_eqs: Default::default(),
            bound_rewrites: Default::default(),
            rewritten_facts: Default::default(),
            derived_instances: Default::default(),
            tried_ho_insts: Default::default(),
            tried_interleaved: Default::default(),
            unpacked_ex_hyps: Default::default(),
            unpacked_and_hyps: Default::default(),
            unpacked_ex_premises: Default::default(),
            ho_der_done: Default::default(),
            ho_der_superseded: Default::default(),
            set_der_done: Default::default(),
            shadowed_premises: Default::default(),
            instantiated_ho_premises: Default::default(),
            goal_unfolded: Default::default(),
            total_ho_instances: Default::default(),
            set_def_insts: Default::default(),
            strip_depth: Default::default(),
            eliminated_church_disj: Default::default(),
            failed_beta: Default::default(),
            progress: Default::default(),
            ever_progressed: Default::default(),
            pure_macro_unfolded: Default::default(),
            unfolds_this_round: Default::default(),
            clean_ind_tried_goal: None,
        }
    }

    /// Build a 0-TCB premise subset omitting ONLY premises that were actually shadowed
    /// (tautologies, β-normed, `Set`-DER simplified) or instantiated into `work_ctx`
    /// `CutLemma`s during this `ho_reduce` run, whenever local `(work_ctx, work_goal)`
    /// contains no active non-`Set` HO constructs. Never drops uninstantiated `Forall_HO`
    /// premises, avoiding wasted incomplete subset probes while still enabling single-sorted
    /// `abs_fof` `SetTemplate` superposition whenever all HO premises were instantiated.
    pub(super) fn abs_fof_premise_subset(
        &self,
        problem: &SolverProblem<'_, G>,
    ) -> Option<Vec<usize>> {
        if problem.premises.is_empty()
            || self.work_ctx.types().iter().any(|ty| *ty != CoreType::Set)
            || term_has_active_non_set_ho(self.work_goal.term())
            || self
                .work_ctx
                .hypotheses()
                .iter()
                .any(|h| term_has_active_non_set_ho(h.term()))
        {
            return None;
        }
        let keep: Vec<usize> = problem
            .premises
            .iter()
            .enumerate()
            .filter_map(|(ix, _)| {
                (!self.shadowed_premises.contains(&ix)
                    && !self.instantiated_ho_premises.contains(&ix))
                .then_some(ix)
            })
            .collect();
        (keep.len() < problem.premises.len()).then_some(keep)
    }

    fn reduce_round(
        &mut self,
        problem: &SolverProblem<'_, G>,
        search: &mut Search<'_, '_, G>,
    ) -> Result<Round<G>, IncompleteReason> {
        let mut round = self.prepare(
            problem,
            search.tautology_premises,
            search.budget,
            search.rec,
        )?;
        search.ready()?;
        self.eliminate_boolean_exists(&round, search.budget, search.rec);
        search.ready()?;
        self.eliminate_church_disjunction(&round, search.budget, search.rec);
        search.ready()?;
        let set_only = search.budget.profile == crate::engines::SearchProfile::SetQuantifiers;
        if !search.budget.is_compact() && !set_only {
            self.instantiate_sets(&round, search.budget, search.rec);
            search.ready()?;
        }
        let static_uses = self.unfold_definitions(&round, search.budget, search.rec);
        search.ready()?;
        let static_uses = static_uses.ok_or(IncompleteReason::BudgetExhausted)?;
        if !matches!(
            search.budget.profile,
            crate::engines::SearchProfile::Compact
                | crate::engines::SearchProfile::Opaque
                | crate::engines::SearchProfile::SetQuantifiers
        ) {
            self.rewrite_compounds(&round, search.budget, search.rec);
            search.ready()?;
        }
        self.unfold_under_binders(&round, search.budget, search.rec);
        search.ready()?;
        if !search.budget.limit_expansion() && !set_only {
            self.unfold_inside_lambdas(&round, search.budget, search.rec);
            search.ready()?;
        }
        self.positive_extensionality(&round, search.budget, search.rec);
        search.ready()?;
        self.project_definitions(&round, search.budget, search.rec);
        search.ready()?;
        self.eliminate_predicate_equalities(&round, search.budget, search.rec);
        search.ready()?;
        self.unfold_macros(&mut round, static_uses, search.budget, search.rec);

        Ok(round)
    }

    fn needs_strip(&self, ext_depth: usize, tier2: bool) -> bool {
        // If goal was unfolded into a new `Forall`/`Imp`/`Not`/β-redex, OR if a newly
        // unfolded hypothesis is an `Exists`/`And`/classical-`And`, loop immediately to strip it!
        self.progress
            && self.strip_depth < MAX_STRIP_DEPTH
            && (has_beta_redex(self.work_goal.term())
                || matches!(
                    self.work_goal.term(),
                    CanonicalTerm::Forall(_, _) | CanonicalTerm::Not(_)
                )
                || (matches!(self.work_goal.term(), CanonicalTerm::Imp(_, _))
                    && !(!self.goal_unfolded
                        && tier2
                        && ext_depth < MAX_EXT_DEPTH
                        && extract_conj(self.work_goal.term()).is_some_and(|(_, ca, cb)| {
                            matches!(ca, CanonicalTerm::Forall(_, _))
                                || matches!(cb, CanonicalTerm::Forall(_, _))
                        })))
                || self
                    .work_ctx
                    .hypotheses()
                    .iter()
                    .enumerate()
                    .any(|(ix, h)| {
                        let bix = self.work_ctx.hypotheses().len() - 1 - ix;
                        (!self.unpacked_ex_hyps.contains(&bix)
                            && matches!(h.term(), CanonicalTerm::Exists(_, _)))
                            || (self.work_ctx.hypotheses().len() < 128
                                && !self.unpacked_and_hyps.contains(&bix)
                                && extract_conj(h.term()).is_some_and(|(_, a, b)| {
                                    !self.known_hyps.contains(a) || !self.known_hyps.contains(b)
                                }))
                    }))
    }

    fn generate_instances(
        &mut self,
        round: &Round<G>,
        ex_depth: usize,
        search: &mut Search<'_, '_, G>,
    ) -> Result<bool, IncompleteReason> {
        let mut at_quota = false;
        let rules = self.rules(round);
        let has_guarded_fo = self.has_guarded_fo_biconds(search.budget);
        if (!rules.ho_axioms.is_empty()
            || !rules.guarded_facts.is_empty()
            || !rules.interleaved_ho.is_empty()
            || !rules.ho_arg_cong_cands.is_empty()
            || has_guarded_fo)
            && self.total_ho_instances < max_ho_instances_total(search.budget)
        {
            let cands = self.candidates(round, &rules, search.budget)?;
            search.ready()?;
            self.project_arguments(&rules, &cands, search.budget, search.rec);
            search.ready()?;
            let trigger_index = if rules.ho_axioms.iter().any(|a| !a.triggers.is_empty())
                || !rules.interleaved_ho.is_empty()
                || has_guarded_fo
            {
                let mut credit = 0;
                let Some(idx) = occurrences::Index::build(
                    cands.scan_formulas.iter().enumerate(),
                    occurrences::Scope::Triggers,
                    |n| search.budget.prepay(n, &mut credit).then_some(()),
                ) else {
                    return Err(IncompleteReason::BudgetExhausted);
                };
                Some(idx)
            } else {
                None
            };
            at_quota = self.instantiate(
                round,
                &rules,
                &cands,
                trigger_index.as_ref(),
                search.budget,
                search.rec,
            );
            search.ready()?;
            self.instantiate_guarded(
                round,
                rules,
                &cands,
                trigger_index.as_ref(),
                search.budget,
                search.rec,
            );
        }
        search.ready()?;
        self.detach_implications(round, ex_depth, search.budget, search.rec);

        Ok(at_quota)
    }
}
