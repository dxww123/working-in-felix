//! Finite-Herbrand Effectively Propositional (EPR / Bernays–Schönfinkel) grounding pre-pass.
//!
//! When a single-sorted clause set is completely function-free (every non-variable term is a
//! nullary constant) and its full Herbrand grounding fits within a small clause budget,
//! ground all clauses over the Herbrand universe using zero-node `StepOrigin::GroundInstance`
//! steps and hand them directly to the pure-`std` 2WL CDCL + Ground EUF (`DPLL(T)`) solver.
//!
//! Solves EPR problems (e.g. `SYN444+1`, `SYN511+1`) and
//! certifies satisfiable EPR problems as `CompleteSat` via Herbrand's Theorem (including
//! with equality via the EUF quotient structure `C / ~`).

use std::collections::{BTreeSet, HashMap, HashSet};

use super::avatar::{
    check_euf_conflicts, finalize_sat_unsat_proof, make_lit, run_ground_cdcl_euf_on_arena,
    CdclSolver, EufTemplate, FoEuf, GroundCdclOutcome, SatClauseProof, SatModelOutcome,
};
use super::calculus::{deduplicate_literals, ClauseArena, StepOrigin};
use super::cnf::RawInputClause;
use super::search::SaturationOutcome;
use super::sym_lift::{is_purely_relational_universal, LiftedLemma, SymLiftCtx};
use super::term::{ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymId, VarId};
use crate::engines::BudgetTracker;

const MAX_EPR_CONSTANTS: usize = 48;
const MAX_EPR_GROUND_CLAUSES: usize = 8_192;
const MAX_LAZY_EPR_CONSTANTS: usize = 128;
const MAX_LAZY_EPR_CLAUSES: usize = 2_048;
const MAX_LAZY_EPR_VARS_PER_CLAUSE: usize = 12;
const MAX_LAZY_EPR_SAT_VARS: usize = 8_192;
const MAX_LAZY_EPR_ROUNDS: usize = 256;
const MAX_LAZY_EPR_INSTANCES: usize = 4_096;
const MAX_LAZY_EPR_NEW_PER_ROUND: usize = 32;
const MAX_LAZY_EPR_BT_PER_CLAUSE: usize = 512;

fn collect_epr_term(term: &FoTerm, consts: &mut BTreeSet<SymId>, vars: &mut BTreeSet<VarId>) -> bool {
    match term {
        FoTerm::Var(v) => {
            vars.insert(*v);
            true
        }
        FoTerm::App(sym, args) => {
            if !args.is_empty() {
                return false;
            }
            consts.insert(*sym);
            true
        }
    }
}

fn collect_epr_lit(lit: &FoLit, consts: &mut BTreeSet<SymId>, vars: &mut BTreeSet<VarId>) -> bool {
    match &lit.atom {
        FoAtom::Pred(_, args) => args.iter().all(|a| collect_epr_term(a, consts, vars)),
        FoAtom::Eq(l, r) => collect_epr_term(l, consts, vars) && collect_epr_term(r, consts, vars),
    }
}

fn is_tautology_lits(lits: &[FoLit]) -> bool {
    for (i, l1) in lits.iter().enumerate() {
        if l1.is_eq_tautology() {
            return true;
        }
        for l2 in &lits[i + 1..] {
            if l1.positive != l2.positive && l1.atom.eq_mod_symm(&l2.atom) {
                return true;
            }
        }
    }
    false
}

/// Fast O(n) pre-check deciding whether `base_surviving` is a function-free non-ground EPR
/// clause set before allocating probe trace state.
pub(super) fn is_epr_candidate(
    inputs: &[RawInputClause],
    base_surviving: &[usize],
    many_sorted: bool,
) -> bool {
    if many_sorted || base_surviving.len() < 2 {
        return false;
    }
    let mut any_nonground = false;
    let check_term = |t: &FoTerm, ng: &mut bool| match t {
        FoTerm::Var(_) => {
            *ng = true;
            true
        }
        FoTerm::App(_, args) => args.is_empty(),
    };
    for &idx in base_surviving {
        for lit in &inputs[idx].lits {
            let ok = match &lit.atom {
                FoAtom::Pred(_, args) => args.iter().all(|a| check_term(a, &mut any_nonground)),
                FoAtom::Eq(l, r) => {
                    check_term(l, &mut any_nonground) && check_term(r, &mut any_nonground)
                }
            };
            if !ok {
                return false;
            }
        }
    }
    any_nonground
}

/// Detect and solve small Finite-Herbrand EPR clause sets via complete Herbrand grounding + CDCL(EUF).
#[allow(clippy::too_many_arguments)]
pub(super) fn run_epr_grounding_pass(
    inputs: &[RawInputClause],
    base_surviving: &[usize],
    many_sorted: bool,
    empty_set_sym: SymId,
    ho_app_syms: HashSet<SymId>,
    prop_true_sym: Option<SymId>,
    is_cc_safe: impl Fn(SymId) -> bool,
    budget: &mut BudgetTracker,
    pass_work_cap: usize,
) -> GroundCdclOutcome {
    let unknown = GroundCdclOutcome::Unknown {
        work_used: 0,
        clauses_generated: 0,
    };
    if many_sorted || base_surviving.len() < 2 || pass_work_cap == 0 {
        return unknown;
    }

    let mut consts: BTreeSet<SymId> = BTreeSet::new();
    let mut clause_vars: Vec<Vec<VarId>> = Vec::with_capacity(base_surviving.len());
    let mut any_nonground = false;

    for &idx in base_surviving {
        let mut vars = BTreeSet::new();
        for lit in &inputs[idx].lits {
            if !collect_epr_lit(lit, &mut consts, &mut vars) {
                return unknown;
            }
        }
        if !vars.is_empty() {
            any_nonground = true;
        }
        clause_vars.push(vars.into_iter().collect());
    }
    if !any_nonground {
        return unknown;
    }
    if consts.is_empty() {
        consts.insert(empty_set_sym);
    }
    if consts.len() > MAX_LAZY_EPR_CONSTANTS {
        return unknown;
    }

    let c_len = consts.len();
    // Reserve >= 50% of `budget.max_clauses()` for CDCL learned clauses and EUF conflict lemmas.
    let clause_cap = (budget.max_clauses() / 2).min(MAX_EPR_GROUND_CLAUSES);
    if clause_cap < 4 {
        return unknown;
    }
    let mut fits_eager = c_len <= MAX_EPR_CONSTANTS;
    let mut est_total: usize = 0;
    if fits_eager {
        for vars in &clause_vars {
            let mut insts: usize = 1;
            for _ in 0..vars.len() {
                insts = insts.saturating_mul(c_len);
                if insts > clause_cap {
                    fits_eager = false;
                    break;
                }
            }
            if !fits_eager {
                break;
            }
            est_total = est_total.saturating_add(insts);
            if est_total > clause_cap {
                fits_eager = false;
                break;
            }
        }
    }
    if !fits_eager {
        return run_lazy_epr_pass(
            inputs,
            base_surviving,
            &consts,
            &clause_vars,
            ho_app_syms,
            prop_true_sym,
            &is_cc_safe,
            budget,
            pass_work_cap,
        );
    }

    let const_terms: Vec<FoTerm> = consts
        .into_iter()
        .map(|s| FoTerm::constant(s))
        .collect();
    let mut arena = ClauseArena::new();
    let mut ground_cids: Vec<ClauseId> = Vec::with_capacity(est_total);
    let mut ground_iters = 0usize;
    let mut work_units = 0usize;

    for (&idx, vars) in base_surviving.iter().zip(clause_vars.iter()) {
        let inp = &inputs[idx];
        let dist = if inp.meta.is_conjecture { 0 } else { 1 };
        let parent_cid = arena.alloc(inp.lits.clone(), StepOrigin::Input(inp.meta.clone()), 0, dist);
        if vars.is_empty() {
            let cid = deduplicate_literals(parent_cid, &mut arena);
            ground_cids.push(cid);
            continue;
        }
        let k = vars.len();
        let mut digits = vec![0usize; k];
        loop {
            if ground_cids.len() >= clause_cap {
                return GroundCdclOutcome::Unknown {
                    work_used: work_units,
                    clauses_generated: ground_cids.len(),
                };
            }
            if ground_iters.is_multiple_of(32) {
                if work_units >= pass_work_cap || !budget.consume_work(1) {
                    return GroundCdclOutcome::Unknown {
                        work_used: work_units,
                        clauses_generated: ground_cids.len(),
                    };
                }
                work_units += 1;
            }
            ground_iters += 1;
            let mut subst = FoSubst::new();
            for (vi, &v) in vars.iter().enumerate() {
                subst.bind(v, const_terms[digits[vi]].clone());
            }
            let g_lits: Vec<FoLit> = inp.lits.iter().map(|l| subst.apply_lit(l)).collect();
            if !is_tautology_lits(&g_lits) {
                let raw = arena.alloc(
                    g_lits,
                    StepOrigin::GroundInstance {
                        parent: parent_cid,
                        subst,
                    },
                    0,
                    dist,
                );
                let cid = deduplicate_literals(raw, &mut arena);
                ground_cids.push(cid);
            }
            // Increment base-`c_len` counter.
            let mut carry = true;
            for d in digits.iter_mut().rev() {
                *d += 1;
                if *d < c_len {
                    carry = false;
                    break;
                }
                *d = 0;
            }
            if carry {
                break;
            }
        }
    }

    let n_grounded = ground_cids.len();
    let rem_cap = pass_work_cap.saturating_sub(work_units);
    match run_ground_cdcl_euf_on_arena(arena, ground_cids, true, is_cc_safe, budget, rem_cap) {
        GroundCdclOutcome::Refuted(super::search::SaturationOutcome::Refuted {
            arena,
            empty_clause,
            work_used,
            clauses_generated,
        }) => GroundCdclOutcome::Refuted(super::search::SaturationOutcome::Refuted {
            arena,
            empty_clause,
            work_used: work_used.saturating_add(work_units),
            clauses_generated: clauses_generated.max(n_grounded),
        }),
        GroundCdclOutcome::CompleteSat {
            work_used,
            clauses_generated,
        } => GroundCdclOutcome::CompleteSat {
            work_used: work_used.saturating_add(work_units),
            clauses_generated: clauses_generated.max(n_grounded),
        },
        GroundCdclOutcome::Unknown {
            work_used,
            clauses_generated,
        } => GroundCdclOutcome::Unknown {
            work_used: work_used.saturating_add(work_units),
            clauses_generated: clauses_generated.max(n_grounded),
        },
        other => other,
    }
}

#[derive(Clone, Copy)]
enum EprArg {
    Var(usize),
    Const(usize),
}

enum EprAtom {
    Pred(SymId, Vec<EprArg>),
    Eq(EprArg, EprArg),
}

struct EprLit {
    positive: bool,
    atom: EprAtom,
}

struct EprClause {
    parent_cid: ClauseId,
    dist: u8,
    vars: Vec<VarId>,
    lits: Vec<EprLit>,
    raw_lits: Vec<FoLit>,
}

fn lifted_to_epr_clause(lem: LiftedLemma) -> Option<EprClause> {
    let mut lits = Vec::with_capacity(lem.lits.len());
    for lit in &lem.lits {
        let atom = match &lit.atom {
            FoAtom::Pred(p, args) => {
                let mut ea = Vec::with_capacity(args.len());
                for a in args {
                    let FoTerm::Var(v) = a else { return None };
                    ea.push(EprArg::Var(v.index() as usize));
                }
                EprAtom::Pred(*p, ea)
            }
            FoAtom::Eq(FoTerm::Var(vl), FoTerm::Var(vr)) => {
                EprAtom::Eq(EprArg::Var(vl.index() as usize), EprArg::Var(vr.index() as usize))
            }
            _ => return None,
        };
        lits.push(EprLit {
            positive: lit.positive,
            atom,
        });
    }
    Some(EprClause {
        parent_cid: lem.cid,
        dist: 1,
        vars: lem.vars,
        lits,
        raw_lits: lem.lits,
    })
}

struct ModelView {
    const_rep: Vec<usize>,
    reps: Vec<usize>,
    pos_pred_sets: HashMap<SymId, HashSet<Vec<usize>>>,
    pos_pred_lists: HashMap<SymId, Vec<Vec<usize>>>,
}

impl ModelView {
    fn eval_arg(&self, arg: EprArg, binding: &[Option<usize>]) -> Option<usize> {
        match arg {
            EprArg::Var(vi) => binding[vi],
            EprArg::Const(ci) => Some(self.const_rep[ci]),
        }
    }

    fn eval_lit(
        &self,
        lit: &EprLit,
        binding: &[Option<usize>],
        scratch: &mut Vec<usize>,
    ) -> Option<bool> {
        match &lit.atom {
            EprAtom::Pred(sym, args) => {
                scratch.clear();
                for &a in args {
                    scratch.push(self.eval_arg(a, binding)?);
                }
                let is_true = self
                    .pos_pred_sets
                    .get(sym)
                    .is_some_and(|set| set.contains(scratch.as_slice()));
                Some(is_true == lit.positive)
            }
            EprAtom::Eq(l, r) => {
                let rl = self.eval_arg(*l, binding)?;
                let rr = self.eval_arg(*r, binding)?;
                Some((rl == rr) == lit.positive)
            }
        }
    }
}

/// Backtrack over EUF representatives to find one assignment falsifying EVERY literal of `cl`
/// under `model`. Returns `(found_falsifying, exhausted_cleanly)` where `exhausted_cleanly == false`
/// indicates the backtracking cap `bt_limit` was reached (fail-closed for `CompleteSat`).
fn find_falsifying_assignment(
    cl: &EprClause,
    model: &ModelView,
    binding: &mut [Option<usize>],
    scratch: &mut Vec<usize>,
    bt_steps: &mut usize,
    bt_limit: usize,
) -> (bool, bool) {
    *bt_steps += 1;
    if *bt_steps > bt_limit {
        return (false, false);
    }

    // 1. Check all currently-bound literals (prune immediately if any literal is satisfied),
    //    and simultaneously locate the most constrained unbound literal.
    let mut best_neg_pred: Option<(usize, usize)> = None; // (lit_idx, tuple_count)
    let mut unit_neg_eq: Option<(usize, usize)> = None; // (var_idx, target_rep)
    let mut any_unbound_lit = false;

    for (li, lit) in cl.lits.iter().enumerate() {
        if let Some(sat) = model.eval_lit(lit, binding, scratch) {
            if sat {
                return (false, true);
            }
            continue;
        }
        any_unbound_lit = true;
        match &lit.atom {
            EprAtom::Pred(sym, _) if !lit.positive => {
                let cnt = model.pos_pred_lists.get(sym).map_or(0, Vec::len);
                if cnt == 0 {
                    // `¬P(args)` cannot be falsified when `P` is empty in `model`!
                    return (false, true);
                }
                if best_neg_pred.is_none_or(|(_, old)| cnt < old) {
                    best_neg_pred = Some((li, cnt));
                }
            }
            EprAtom::Eq(a, b) if !lit.positive && unit_neg_eq.is_none() => {
                match (model.eval_arg(*a, binding), model.eval_arg(*b, binding)) {
                    (Some(rep), None) => {
                        if let EprArg::Var(v) = *b {
                            unit_neg_eq = Some((v, rep));
                        }
                    }
                    (None, Some(rep)) => {
                        if let EprArg::Var(v) = *a {
                            unit_neg_eq = Some((v, rep));
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    if !any_unbound_lit {
        // Every literal evaluated to `false` under `binding` -> falsifying instance found!
        // Assign any unused variables (if any) to `model.reps[0]`.
        for slot in binding.iter_mut() {
            if slot.is_none() {
                *slot = Some(model.reps[0]);
            }
        }
        return (true, true);
    }

    // Priority 0: forced negative equality `v != rep` -> `v` MUST equal `rep` to falsify.
    if let Some((v, rep)) = unit_neg_eq {
        binding[v] = Some(rep);
        let res = find_falsifying_assignment(cl, model, binding, scratch, bt_steps, bt_limit);
        if res.0 {
            return res;
        }
        binding[v] = None;
        return res;
    }

    // Priority 1: negative predicate `¬P(args)` -> only tuples currently TRUE in `model` can falsify it.
    if let Some((li, _)) = best_neg_pred {
        let EprAtom::Pred(sym, ref args) = cl.lits[li].atom else {
            unreachable!();
        };
        let Some(tuples) = model.pos_pred_lists.get(&sym) else {
            return (false, true);
        };
        let mut all_clean = true;
        let mut assigned: Vec<usize> = Vec::with_capacity(args.len());
        for tup in tuples {
            assigned.clear();
            let mut ok = true;
            for (&arg, &rep_val) in args.iter().zip(tup.iter()) {
                match arg {
                    EprArg::Const(ci) => {
                        if model.const_rep[ci] != rep_val {
                            ok = false;
                            break;
                        }
                    }
                    EprArg::Var(vi) => {
                        if let Some(cur) = binding[vi] {
                            if cur != rep_val {
                                ok = false;
                                break;
                            }
                        } else {
                            binding[vi] = Some(rep_val);
                            assigned.push(vi);
                        }
                    }
                }
            }
            if ok {
                let (found, clean) =
                    find_falsifying_assignment(cl, model, binding, scratch, bt_steps, bt_limit);
                if found {
                    return (true, true);
                }
                all_clean &= clean;
            }
            for &vi in &assigned {
                binding[vi] = None;
            }
            if !all_clean {
                return (false, false);
            }
        }
        return (false, all_clean);
    }

    // Priority 2: pick first unbound variable and branch over distinct EUF representatives.
    let Some(v) = binding.iter().position(Option::is_none) else {
        return (false, true);
    };
    let mut all_clean = true;
    for &rep in &model.reps {
        binding[v] = Some(rep);
        let (found, clean) =
            find_falsifying_assignment(cl, model, binding, scratch, bt_steps, bt_limit);
        if found {
            return (true, true);
        }
        binding[v] = None;
        all_clean &= clean;
        if !all_clean {
            return (false, false);
        }
    }
    (false, all_clean)
}

/// Model-driven lazy EPR grounding loop (adapted from `mrs-search/src/epr_ground.rs`, upgraded
/// with incremental `CdclSolver` + `EufTemplate` equality quotient checking and exact
/// `StepOrigin::GroundInstance` + `SatChain` + `GroundEufLemma` proof logging!).
#[allow(clippy::too_many_arguments)]
fn run_lazy_epr_pass(
    inputs: &[RawInputClause],
    base_surviving: &[usize],
    consts: &BTreeSet<SymId>,
    clause_vars: &[Vec<VarId>],
    ho_app_syms: HashSet<SymId>,
    prop_true_sym: Option<SymId>,
    is_cc_safe: &impl Fn(SymId) -> bool,
    budget: &mut BudgetTracker,
    pass_work_cap: usize,
) -> GroundCdclOutcome {
    let unknown_0 = GroundCdclOutcome::Unknown {
        work_used: 0,
        clauses_generated: 0,
    };
    if base_surviving.len() > MAX_LAZY_EPR_CLAUSES
        || base_surviving.len() > budget.max_clauses()
        || clause_vars
            .iter()
            .any(|vs| vs.len() > MAX_LAZY_EPR_VARS_PER_CLAUSE)
        || pass_work_cap < 4
        || budget.max_clauses() < 32
    {
        return unknown_0;
    }

    // Anchor `const_syms[0]` on a conjecture constant first (falling back to a unit constant)
    // so bootstrap focuses on goal-relevant terms rather than an arbitrary minimum `SymId`.
    let mut const_syms: Vec<SymId> = consts.iter().copied().collect();
    let find_first_const = |indices: &[usize], pred: fn(&RawInputClause) -> bool| -> Option<SymId> {
        indices
            .iter()
            .filter(|&&i| pred(&inputs[i]))
            .find_map(|&i| {
                inputs[i].lits.iter().find_map(|l| match &l.atom {
                    FoAtom::Pred(_, args) => args.iter().find_map(|a| match a {
                        FoTerm::App(s, inner) if inner.is_empty() && consts.contains(s) => Some(*s),
                        _ => None,
                    }),
                    FoAtom::Eq(a, b) => [a, b].into_iter().find_map(|t| match t {
                        FoTerm::App(s, inner) if inner.is_empty() && consts.contains(s) => Some(*s),
                        _ => None,
                    }),
                })
            })
    };
    let pivot_const = find_first_const(base_surviving, |c| c.meta.is_conjecture)
        .or_else(|| find_first_const(base_surviving, |c| c.lits.len() == 1));
    if let Some(p) = pivot_const {
        if let Some(pos) = const_syms.iter().position(|&s| s == p) {
            const_syms.swap(0, pos);
        }
    }
    let const_terms: Vec<FoTerm> = const_syms
        .iter()
        .map(|&s| FoTerm::constant(s))
        .collect();
    let sym_to_cidx: HashMap<SymId, usize> = const_syms
        .iter()
        .enumerate()
        .map(|(i, &s)| (s, i))
        .collect();
    let c_len = const_syms.len();

    let mut has_eq = false;
    let mut all_preds_cc_safe = true;
    let mut arena = ClauseArena::new();
    let mut lift_ctx = SymLiftCtx::with_ho_syms(ho_app_syms, prop_true_sym);
    if budget.is_tier2() {
        lift_ctx.enable_deep_limits();
    }
    let mut ground_inps: Vec<(usize, ClauseId)> = Vec::new();
    let mut ng_clauses: Vec<EprClause> = Vec::new();

    for (&inp_idx, vars) in base_surviving.iter().zip(clause_vars.iter()) {
        let inp = &inputs[inp_idx];
        let dist = if inp.meta.is_conjecture { 0 } else { 1 };
        let parent_cid = arena.alloc(inp.lits.clone(), StepOrigin::Input(inp.meta.clone()), 0, dist);
        for lit in &inp.lits {
            match &lit.atom {
                FoAtom::Eq(_, _) => has_eq = true,
                FoAtom::Pred(p, args) if !args.is_empty() && !is_cc_safe(*p) => {
                    all_preds_cc_safe = false;
                }
                _ => {}
            }
        }
        if vars.is_empty() {
            let cid = deduplicate_literals(parent_cid, &mut arena);
            ground_inps.push((inp_idx, cid));
        } else {
            if is_purely_relational_universal(
                &inp.lits,
                &inp.meta,
                lift_ctx.ho_app_syms(),
                lift_ctx.prop_true_sym(),
            ) {
                lift_ctx.register_relational(parent_cid);
            }
            let var_to_local: HashMap<VarId, usize> = vars
                .iter()
                .enumerate()
                .map(|(i, &v)| (v, i))
                .collect();
            let cvt_arg = |t: &FoTerm| -> Option<EprArg> {
                match t {
                    FoTerm::Var(v) => var_to_local.get(v).copied().map(EprArg::Var),
                    FoTerm::App(s, a) if a.is_empty() => sym_to_cidx.get(s).copied().map(EprArg::Const),
                    _ => None,
                }
            };
            let mut lits = Vec::with_capacity(inp.lits.len());
            for lit in &inp.lits {
                let atom = match &lit.atom {
                    FoAtom::Pred(p, args) => {
                        let Some(ea) = args.iter().map(cvt_arg).collect::<Option<Vec<_>>>() else {
                            return unknown_0;
                        };
                        EprAtom::Pred(*p, ea)
                    }
                    FoAtom::Eq(l, r) => {
                        let (Some(el), Some(er)) = (cvt_arg(l), cvt_arg(r)) else {
                            return unknown_0;
                        };
                        EprAtom::Eq(el, er)
                    }
                };
                lits.push(EprLit {
                    positive: lit.positive,
                    atom,
                });
            }
            ng_clauses.push(EprClause {
                parent_cid,
                dist,
                vars: vars.clone(),
                lits,
                raw_lits: inp.lits.clone(),
            });
        }
    }

    if ng_clauses.is_empty() {
        return unknown_0;
    }

    let mut work_used = 0usize;
    let charge = |work_used: &mut usize, units: usize, budget: &mut BudgetTracker| -> bool {
        if units == 0 {
            return true;
        }
        if work_used.saturating_add(units) > pass_work_cap || !budget.consume_work(units) {
            return false;
        }
        *work_used += units;
        true
    };
    if !charge(&mut work_used, (base_surviving.len() / 32).max(1), budget) {
        return GroundCdclOutcome::Unknown {
            work_used,
            clauses_generated: 0,
        };
    }

    let inst_cap = (budget.max_clauses() / 2).min(MAX_LAZY_EPR_INSTANCES);
    if ground_inps.len() > inst_cap {
        return GroundCdclOutcome::Unknown {
            work_used,
            clauses_generated: 0,
        };
    }
    let mut sat = CdclSolver::new(0);
    let mut atom_to_var: HashMap<FoAtom, usize> = HashMap::new();
    let mut var_atoms: Vec<FoAtom> = Vec::new();
    let mut seen_sat_clauses: HashSet<Vec<u32>> = HashSet::new();
    let mut instances_added = 0usize;
    let mut euf_dirty = false;
    let mut euf_disabled = false;
    let mut euf_eq_count = 0usize;
    let mut euf_tpl: Option<EufTemplate> = None;
    let mut euf_scratch: Option<FoEuf> = None;

    let intern_atom = |atom: &FoAtom,
                       sat: &mut CdclSolver,
                       arena: &mut ClauseArena,
                       atom_to_var: &mut HashMap<FoAtom, usize>,
                       var_atoms: &mut Vec<FoAtom>,
                       seen_sat_clauses: &mut HashSet<Vec<u32>>,
                       euf_eq_count: &mut usize,
                       euf_dirty: &mut bool|
     -> Result<Option<usize>, usize> {
        let key = atom.canonical_eq_key();
        if let Some(&v) = atom_to_var.get(&key) {
            return Ok(Some(v));
        }
        if var_atoms.len() >= MAX_LAZY_EPR_SAT_VARS {
            return Ok(None);
        }
        // Closed-world default phase `false` keeps new atoms aligned with `I(M)`.
        let v = sat.ensure_var_with_phase(false);
        let mut is_refl = false;
        match &key {
            FoAtom::Eq(l, r) => {
                *euf_eq_count += 1;
                *euf_dirty = true;
                if l == r {
                    is_refl = true;
                }
            }
            FoAtom::Pred(sym, args) if !args.is_empty() && is_cc_safe(*sym) => {
                *euf_dirty = true;
            }
            _ => {}
        }
        atom_to_var.insert(key.clone(), v);
        var_atoms.push(key);
        if is_refl {
            // Eagerly seed `+(c = c)` as a level-0 `GroundEufLemma` so `c != c` resolves immediately.
            let unit_lits = vec![make_lit(v, true)];
            if seen_sat_clauses.insert(unit_lits.clone()) {
                let refl_cid = arena.alloc(
                    vec![FoLit {
                        positive: true,
                        atom: var_atoms[v].clone(),
                    }],
                    StepOrigin::GroundEufLemma,
                    0,
                    0,
                );
                if let Err(root) = sat.add_clause_dynamic(unit_lits, SatClauseProof::EufLemma(refl_cid)) {
                    return Err(root);
                }
            }
        }
        Ok(Some(v))
    };

    let finish_unsat = |root: usize,
                        sat: &mut CdclSolver,
                        var_atoms: &[FoAtom],
                        arena: &mut ClauseArena,
                        lift_ctx: &mut SymLiftCtx,
                        budget: &mut BudgetTracker,
                        work_used: &mut usize,
                        instances_added: usize|
     -> GroundCdclOutcome {
        let trim_cap = (pass_work_cap.saturating_sub(*work_used) / 4)
            .min(budget.remaining_work() / 4);
        let Some(empty) = finalize_sat_unsat_proof(
            root,
            sat,
            var_atoms,
            arena,
            trim_cap,
            lift_ctx.is_active().then_some(lift_ctx),
            |units| {
                if work_used.saturating_add(units) > pass_work_cap || !budget.consume_work(units) {
                    return false;
                }
                *work_used += units;
                true
            },
        ) else {
            return GroundCdclOutcome::Unknown {
                work_used: *work_used,
                clauses_generated: instances_added,
            };
        };
        if arena.get(empty).is_empty() {
            GroundCdclOutcome::Refuted(SaturationOutcome::Refuted {
                arena: std::mem::replace(arena, ClauseArena::new()),
                empty_clause: empty,
                work_used: *work_used,
                clauses_generated: instances_added,
            })
        } else {
            GroundCdclOutcome::Unknown {
                work_used: *work_used,
                clauses_generated: instances_added,
            }
        }
    };

    // Seed all ground input clauses first.
    for (_, cid) in ground_inps {
        let (is_empty, is_taut, lits_clone) = {
            let cl = arena.get(cid);
            (cl.is_empty(), cl.is_tautology(), cl.lits.clone())
        };
        if is_empty {
            return GroundCdclOutcome::Refuted(SaturationOutcome::Refuted {
                arena,
                empty_clause: cid,
                work_used,
                clauses_generated: instances_added + 1,
            });
        }
        if is_taut {
            continue;
        }
        let mut sat_lits = Vec::with_capacity(lits_clone.len());
        for l in &lits_clone {
            match intern_atom(
                &l.atom,
                &mut sat,
                &mut arena,
                &mut atom_to_var,
                &mut var_atoms,
                &mut seen_sat_clauses,
                &mut euf_eq_count,
                &mut euf_dirty,
            ) {
                Err(root) => {
                    return finish_unsat(
                        root,
                        &mut sat,
                        &var_atoms,
                        &mut arena,
                        &mut lift_ctx,
                        budget,
                        &mut work_used,
                        instances_added,
                    );
                }
                Ok(None) => {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
                Ok(Some(v)) => sat_lits.push(make_lit(v, l.positive)),
            }
        }
        sat_lits.sort_unstable();
        sat_lits.dedup();
        if !seen_sat_clauses.insert(sat_lits.clone()) {
            continue;
        }
        instances_added += 1;
        if let Err(root) = sat.add_clause_dynamic(sat_lits, SatClauseProof::Input(cid)) {
            return finish_unsat(
                root,
                &mut sat,
                &var_atoms,
                &mut arena,
                &mut lift_ctx,
                budget,
                &mut work_used,
                instances_added,
            );
        }
    }

    // Seed one all-`const_terms[0]` ground instance per non-ground clause as bootstrap.
    for cl in &ng_clauses {
        if instances_added >= inst_cap {
            break;
        }
        let mut subst = FoSubst::new();
        for &v in &cl.vars {
            subst.bind(v, const_terms[0].clone());
        }
        let g_lits: Vec<FoLit> = cl
            .raw_lits
            .iter()
            .map(|l| subst.apply_lit(l))
            .collect();
        if is_tautology_lits(&g_lits) {
            continue;
        }
        let mut sat_lits = Vec::with_capacity(g_lits.len());
        for l in &g_lits {
            match intern_atom(
                &l.atom,
                &mut sat,
                &mut arena,
                &mut atom_to_var,
                &mut var_atoms,
                &mut seen_sat_clauses,
                &mut euf_eq_count,
                &mut euf_dirty,
            ) {
                Err(root) => {
                    return finish_unsat(
                        root,
                        &mut sat,
                        &var_atoms,
                        &mut arena,
                        &mut lift_ctx,
                        budget,
                        &mut work_used,
                        instances_added,
                    );
                }
                Ok(None) => {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
                Ok(Some(v)) => sat_lits.push(make_lit(v, l.positive)),
            }
        }
        sat_lits.sort_unstable();
        sat_lits.dedup();
        if !seen_sat_clauses.insert(sat_lits.clone()) {
            continue;
        }
        let raw = arena.alloc(
            g_lits,
            StepOrigin::GroundInstance {
                parent: cl.parent_cid,
                subst,
            },
            0,
            cl.dist,
        );
        let cid = deduplicate_literals(raw, &mut arena);
        instances_added += 1;
        if let Err(root) = sat.add_clause_dynamic(sat_lits, SatClauseProof::Input(cid)) {
            return finish_unsat(
                root,
                &mut sat,
                &var_atoms,
                &mut arena,
                &mut lift_ctx,
                budget,
                &mut work_used,
                instances_added,
            );
        }
    }

    let lift_max_arena = budget.max_clauses().saturating_mul(2).max(16_384);
    sat.harvest_l0_diseq_units(
        &var_atoms,
        &mut arena,
        &mut lift_ctx.l0_diseq_units,
        lift_max_arena,
    );
    let max_lazy_rounds = if budget.is_tier2() {
        1_024
    } else {
        MAX_LAZY_EPR_ROUNDS
    };
    let mut cursor = 0usize;
    let mut eval_scratch: Vec<usize> = Vec::new();
    let mut bt_credit = 0usize;
    let mut lift_chunk_confl = 16usize;
    for _round in 0..max_lazy_rounds {
        let rem_work = pass_work_cap
            .saturating_sub(work_used)
            .min(budget.remaining_work());
        let rem_clauses = budget.max_clauses().saturating_sub(sat.clauses.len());
        let max_confl = rem_work.saturating_mul(4).min(rem_clauses).min(2_000);
        if max_confl == 0 {
            return GroundCdclOutcome::Unknown {
                work_used,
                clauses_generated: instances_added,
            };
        }
        let chunk_confl =
            if lift_ctx.is_active() && lift_ctx.can_lift_in_search() && max_confl > lift_chunk_confl
            {
                lift_chunk_confl
            } else {
                max_confl
            };
        match sat.solve_for_model(chunk_confl) {
            SatModelOutcome::Unsat(root) => {
                let c_work = (sat.last_conflicts / 4).min(rem_work);
                let _ = charge(&mut work_used, c_work, budget);
                return finish_unsat(
                    root,
                    &mut sat,
                    &var_atoms,
                    &mut arena,
                    &mut lift_ctx,
                    budget,
                    &mut work_used,
                    instances_added,
                );
            }
            SatModelOutcome::BudgetExceeded => {
                let c_work = (sat.last_conflicts / 4).max(1).min(rem_work);
                if !charge(&mut work_used, c_work, budget) || chunk_confl >= max_confl {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
                let lifted = lift_ctx.lift_recent_learned(
                    &sat.clauses,
                    &var_atoms,
                    4,
                    lift_max_arena,
                    &mut arena,
                );
                if lifted.is_empty() {
                    lift_chunk_confl = (lift_chunk_confl * 2).min(128);
                } else {
                    lift_chunk_confl = 16;
                    for lem in lifted {
                        let sym_pairs = lem.sym_pairs.clone();
                        if let Some(ec) = lifted_to_epr_clause(lem) {
                            // Eagerly seed up to 24 canonical symmetry-breaking instances of the
                            // newly lifted lemma directly into CDCL during conflict storms so
                            // symmetric Ramsey subtrees collapse before CDCL expands them.
                            if (1..=3).contains(&ec.vars.len()) && const_terms.len() <= 32 {
                                let k = ec.vars.len();
                                let n_c = const_terms.len();
                                let mut seeded_cnt = 0usize;
                                let mut tup = vec![0usize; k];
                                let mut done = n_c == 0;
                                while !done && seeded_cnt < 24 && instances_added < inst_cap {
                                    let sym_ok = sym_pairs.iter().all(|&(a, b)| tup[a] < tup[b]);
                                    if sym_ok {
                                        let mut subst = FoSubst::new();
                                        for (vi, &var) in ec.vars.iter().enumerate() {
                                            subst.bind(var, const_terms[tup[vi]].clone());
                                        }
                                        let raw_g_lits: Vec<FoLit> =
                                            ec.raw_lits.iter().map(|l| subst.apply_lit(l)).collect();
                                        if !is_tautology_lits(&raw_g_lits) {
                                            let eff_lits = lift_ctx
                                                .preview_stripped_lits(ec.parent_cid, &raw_g_lits);
                                            let mut sat_lits = Vec::with_capacity(eff_lits.len());
                                            let mut ok = true;
                                            for l in &eff_lits {
                                                match intern_atom(
                                                    &l.atom,
                                                    &mut sat,
                                                    &mut arena,
                                                    &mut atom_to_var,
                                                    &mut var_atoms,
                                                    &mut seen_sat_clauses,
                                                    &mut euf_eq_count,
                                                    &mut euf_dirty,
                                                ) {
                                                    Err(root) => {
                                                        return finish_unsat(
                                                            root,
                                                            &mut sat,
                                                            &var_atoms,
                                                            &mut arena,
                                                            &mut lift_ctx,
                                                            budget,
                                                            &mut work_used,
                                                            instances_added,
                                                        );
                                                    }
                                                    Ok(None) => {
                                                        ok = false;
                                                        break;
                                                    }
                                                    Ok(Some(v)) => {
                                                        sat_lits.push(make_lit(v, l.positive));
                                                    }
                                                }
                                            }
                                            if ok {
                                                sat_lits.sort_unstable();
                                                sat_lits.dedup();
                                                if seen_sat_clauses.insert(sat_lits.clone()) {
                                                    let cid = lift_ctx.alloc_ground_instance_stripped(
                                                        ec.parent_cid,
                                                        ec.dist,
                                                        subst,
                                                        raw_g_lits,
                                                        &mut arena,
                                                    );
                                                    instances_added += 1;
                                                    seeded_cnt += 1;
                                                    if let Err(root) = sat.add_clause_dynamic(
                                                        sat_lits,
                                                        SatClauseProof::Input(cid),
                                                    ) {
                                                        return finish_unsat(
                                                            root,
                                                            &mut sat,
                                                            &var_atoms,
                                                            &mut arena,
                                                            &mut lift_ctx,
                                                            budget,
                                                            &mut work_used,
                                                            instances_added,
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    // Advance lexicographic tuple.
                                    let mut pos = k;
                                    while pos > 0 {
                                        pos -= 1;
                                        tup[pos] += 1;
                                        if tup[pos] < n_c {
                                            break;
                                        }
                                        tup[pos] = 0;
                                        if pos == 0 {
                                            done = true;
                                        }
                                    }
                                }
                            }
                            ng_clauses.push(ec);
                        }
                    }
                }
                continue;
            }
            SatModelOutcome::Sat => {
                if !charge(&mut work_used, (sat.last_conflicts / 4).max(1), budget) {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
                if lift_ctx.is_active() && lift_ctx.can_lift_in_search() && sat.last_conflicts >= 4 {
                    for lem in lift_ctx.lift_recent_learned(
                        &sat.clauses,
                        &var_atoms,
                        3,
                        lift_max_arena,
                        &mut arena,
                    ) {
                        if let Some(ec) = lifted_to_epr_clause(lem) {
                            ng_clauses.push(ec);
                        }
                    }
                }
            }
        }

        // If equalities exist, check EUF consistency of the current SAT model first!
        if has_eq && euf_eq_count > 0 && !euf_disabled {
            if euf_dirty {
                euf_dirty = false;
                if !charge(&mut work_used, (var_atoms.len() / 64).max(1), budget) {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
                if let Some(tpl) = EufTemplate::try_build(&var_atoms, is_cc_safe, 8_192, 32_768) {
                    let n = tpl.nodes.len();
                    euf_scratch = Some(FoEuf::new(n));
                    euf_tpl = Some(tpl);
                } else {
                    euf_tpl = None;
                    euf_scratch = None;
                    euf_disabled = true;
                }
            }
            if let (Some(tpl), Some(euf)) = (&euf_tpl, &mut euf_scratch) {
                let cost = ((tpl.nodes.len() + tpl.eq_var_ids.len() + tpl.pred_atom_count) / 512)
                    .max(1);
                if !charge(&mut work_used, cost, budget) {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
                let confls = check_euf_conflicts(tpl, euf, &sat, &var_atoms, 8);
                if !confls.is_empty() {
                    let mut added_euf = false;
                    for (mut sat_lits, fo_lits) in confls {
                        sat_lits.sort_unstable();
                        sat_lits.dedup();
                        if sat_lits.is_empty() || !seen_sat_clauses.insert(sat_lits.clone()) {
                            continue;
                        }
                        if instances_added >= inst_cap {
                            return GroundCdclOutcome::Unknown {
                                work_used,
                                clauses_generated: instances_added,
                            };
                        }
                        let lemma_cid = arena.alloc(fo_lits, StepOrigin::GroundEufLemma, 0, 0);
                        instances_added += 1;
                        added_euf = true;
                        if let Err(root) = sat
                            .add_clause_dynamic(sat_lits, SatClauseProof::EufLemma(lemma_cid))
                        {
                            return finish_unsat(
                                root,
                                &mut sat,
                                &var_atoms,
                                &mut arena,
                                &mut lift_ctx,
                                budget,
                                &mut work_used,
                                instances_added,
                            );
                        }
                    }
                    if added_euf {
                        continue;
                    }
                    // Defensive fail-closed: never certify SAT after an unresolved EUF conflict.
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
            }
        }

        if instances_added >= inst_cap {
            return GroundCdclOutcome::Unknown {
                work_used,
                clauses_generated: instances_added,
            };
        }
        if !charge(&mut work_used, (var_atoms.len() / 64).max(1), budget) {
            return GroundCdclOutcome::Unknown {
                work_used,
                clauses_generated: instances_added,
            };
        }

        // Build quotient Herbrand model view `I(M)` from `sat.val`.
        let mut const_rep: Vec<usize> = (0..c_len).collect();
        if has_eq && euf_eq_count > 0 {
            fn uf_find(p: &mut [usize], mut x: usize) -> usize {
                while p[x] != x {
                    p[x] = p[p[x]];
                    x = p[x];
                }
                x
            }
            for (v, atom) in var_atoms.iter().enumerate() {
                if sat.val[v] > 0 {
                    if let FoAtom::Eq(FoTerm::App(sl, al), FoTerm::App(sr, ar)) = atom {
                        if al.is_empty() && ar.is_empty() {
                            if let (Some(&il), Some(&ir)) =
                                (sym_to_cidx.get(sl), sym_to_cidx.get(sr))
                            {
                                let rl = uf_find(&mut const_rep, il);
                                let rr = uf_find(&mut const_rep, ir);
                                if rl != rr {
                                    let (lo, hi) = if rl < rr { (rl, rr) } else { (rr, rl) };
                                    const_rep[hi] = lo;
                                }
                            }
                        }
                    }
                }
            }
            for i in 0..c_len {
                const_rep[i] = uf_find(&mut const_rep, i);
            }
        }
        let mut reps: Vec<usize> = Vec::with_capacity(c_len);
        for (i, &r) in const_rep.iter().enumerate() {
            if i == r {
                reps.push(i);
            }
        }
        let mut pos_pred_sets: HashMap<SymId, HashSet<Vec<usize>>> = HashMap::new();
        let mut pos_pred_lists: HashMap<SymId, Vec<Vec<usize>>> = HashMap::new();
        for (v, atom) in var_atoms.iter().enumerate() {
            if sat.val[v] > 0 {
                if let FoAtom::Pred(sym, args) = atom {
                    let mut tup = Vec::with_capacity(args.len());
                    let mut ok = true;
                    for a in args {
                        if let FoTerm::App(s, inner) = a {
                            if inner.is_empty() {
                                if let Some(&ci) = sym_to_cidx.get(s) {
                                    tup.push(const_rep[ci]);
                                    continue;
                                }
                            }
                        }
                        ok = false;
                        break;
                    }
                    if ok && pos_pred_sets.entry(*sym).or_default().insert(tup.clone()) {
                        pos_pred_lists.entry(*sym).or_default().push(tup);
                    }
                }
            }
        }
        let model = ModelView {
            const_rep,
            reps,
            pos_pred_sets,
            pos_pred_lists,
        };

        // Search all non-ground clauses for falsifying ground instances under `I(M)`,
        // billing backtracking incrementally so small work caps are never overrun.
        let n_ng = ng_clauses.len();
        let mut added_this_round = 0usize;
        let mut all_exhaustively_verified = true;
        let mut steps_run = 0usize;
        for step in 0..n_ng {
            if added_this_round >= MAX_LAZY_EPR_NEW_PER_ROUND || instances_added >= inst_cap {
                all_exhaustively_verified = false;
                break;
            }
            steps_run += 1;
            let ci = (cursor + step) % n_ng;
            let cl = &ng_clauses[ci];
            let mut binding = vec![None; cl.vars.len()];
            let mut bt_steps = 0usize;
            let (found, clean) = find_falsifying_assignment(
                cl,
                &model,
                &mut binding,
                &mut eval_scratch,
                &mut bt_steps,
                MAX_LAZY_EPR_BT_PER_CLAUSE,
            );
            bt_credit += bt_steps;
            let bt_units = bt_credit / 64;
            if bt_units > 0 {
                bt_credit %= 64;
                if !charge(&mut work_used, bt_units, budget) {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
            }
            if !clean {
                all_exhaustively_verified = false;
            }
            if !found {
                continue;
            }
            let mut subst = FoSubst::new();
            for (&var, &opt_rep) in cl.vars.iter().zip(binding.iter()) {
                let rep = opt_rep.unwrap_or(0);
                subst.bind(var, const_terms[rep].clone());
            }
            let raw_g_lits: Vec<FoLit> = cl
                .raw_lits
                .iter()
                .map(|l| subst.apply_lit(l))
                .collect();
            if is_tautology_lits(&raw_g_lits) {
                all_exhaustively_verified = false;
                continue;
            }
            let eff_lits = lift_ctx.preview_stripped_lits(cl.parent_cid, &raw_g_lits);
            let mut sat_lits = Vec::with_capacity(eff_lits.len());
            for l in &eff_lits {
                match intern_atom(
                    &l.atom,
                    &mut sat,
                    &mut arena,
                    &mut atom_to_var,
                    &mut var_atoms,
                    &mut seen_sat_clauses,
                    &mut euf_eq_count,
                    &mut euf_dirty,
                ) {
                    Err(root) => {
                        return finish_unsat(
                            root,
                            &mut sat,
                            &var_atoms,
                            &mut arena,
                            &mut lift_ctx,
                            budget,
                            &mut work_used,
                            instances_added,
                        );
                    }
                    Ok(None) => {
                        return GroundCdclOutcome::Unknown {
                            work_used,
                            clauses_generated: instances_added,
                        };
                    }
                    Ok(Some(v)) => sat_lits.push(make_lit(v, l.positive)),
                }
            }
            sat_lits.sort_unstable();
            sat_lits.dedup();
            if !seen_sat_clauses.insert(sat_lits.clone()) {
                all_exhaustively_verified = false;
                continue;
            }
            let cid = lift_ctx.alloc_ground_instance_stripped(
                cl.parent_cid,
                cl.dist,
                subst,
                raw_g_lits,
                &mut arena,
            );
            instances_added += 1;
            added_this_round += 1;
            if let Err(root) = sat.add_clause_dynamic(sat_lits, SatClauseProof::Input(cid)) {
                return finish_unsat(
                    root,
                    &mut sat,
                    &var_atoms,
                    &mut arena,
                    &mut lift_ctx,
                    budget,
                    &mut work_used,
                    instances_added,
                );
            }
        }
        cursor = (cursor + steps_run.max(1)) % n_ng;
        if added_this_round == 0 {
            let euf_complete = !has_eq
                || (!euf_disabled
                    && all_preds_cc_safe
                    && (euf_eq_count == 0 || euf_tpl.as_ref().is_some_and(|t| t.complete)));
            return if all_exhaustively_verified && euf_complete {
                GroundCdclOutcome::CompleteSat {
                    work_used,
                    clauses_generated: instances_added,
                }
            } else {
                GroundCdclOutcome::Unknown {
                    work_used,
                    clauses_generated: instances_added,
                }
            };
        }
    }

    GroundCdclOutcome::Unknown {
        work_used,
        clauses_generated: instances_added,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::cnf::{CnfStep, InputClauseMeta, InputSource};
    use std::sync::Arc;

    fn mk_raw(lits: Vec<FoLit>, i: usize) -> RawInputClause {
        RawInputClause {
            lits,
            meta: InputClauseMeta {
                source: InputSource::Premise(i),
                root_source: InputSource::Premise(i),
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: false,
            },
        }
    }

    #[test]
    fn lazy_epr_refutes_and_certifies_large_domain_beyond_eager_cap() {
        // 24 constants with a 4-variable clause (`24^4 = 331,776 >> 8,192`), forcing the
        // model-driven lazy EPR path!
        let p_a = SymId(100);
        let p_b = SymId(101);
        let p_c = SymId(102);
        let p_d = SymId(103);
        let c = |k: u32| FoTerm::constant(SymId(k));
        let v = |i: u32| FoTerm::Var(VarId::new(i, 0));
        let pred = |p: SymId, positive: bool, args: Vec<FoTerm>| FoLit {
            positive,
            atom: FoAtom::pred(p, args),
        };

        // 1. UNSAT: `P_a(c1), P_b(c2), P_c(c3), P_d(c4)` + `P_a(c5)..P_a(c24)` +
        //    `¬P_a(w) ∨ ¬P_b(x) ∨ ¬P_c(y) ∨ ¬P_d(z)` -> lazy EPR finds exact tuple `(c1,c2,c3,c4)`!
        let mut unsat_inputs = vec![
            mk_raw(vec![pred(p_a, true, vec![c(1)])], 0),
            mk_raw(vec![pred(p_b, true, vec![c(2)])], 1),
            mk_raw(vec![pred(p_c, true, vec![c(3)])], 2),
            mk_raw(vec![pred(p_d, true, vec![c(4)])], 3),
            mk_raw(
                vec![
                    pred(p_a, false, vec![v(0)]),
                    pred(p_b, false, vec![v(1)]),
                    pred(p_c, false, vec![v(2)]),
                    pred(p_d, false, vec![v(3)]),
                ],
                4,
            ),
        ];
        for k in 5..=24u32 {
            unsat_inputs.push(mk_raw(vec![pred(p_a, true, vec![c(k)])], k as usize));
        }
        let idx_all: Vec<usize> = (0..unsat_inputs.len()).collect();
        let mut budget = BudgetTracker::new_tier2(crate::SolverBudget {
            max_work: 16_384,
            max_clauses: 4_096,
            ..Default::default()
        });
        let res = run_epr_grounding_pass(
            &unsat_inputs,
            &idx_all,
            false,
            SymId(0),
            HashSet::new(),
            None,
            |_| true,
            &mut budget,
            4_096,
        );
        assert!(
            matches!(res, GroundCdclOutcome::Refuted(_)),
            "lazy EPR must refute 24-constant 4-var UNSAT instance"
        );

        // 2. SAT: drop `P_d(c4)` -> `P_d` is empty -> lazy EPR verifies 0 falsifying instances
        //    and certifies `CompleteSat` immediately!
        let mut sat_inputs = unsat_inputs;
        sat_inputs.remove(3);
        let idx_sat: Vec<usize> = (0..sat_inputs.len()).collect();
        let mut budget2 = BudgetTracker::new_tier2(crate::SolverBudget {
            max_work: 16_384,
            max_clauses: 4_096,
            ..Default::default()
        });
        let res2 = run_epr_grounding_pass(
            &sat_inputs,
            &idx_sat,
            false,
            SymId(0),
            HashSet::new(),
            None,
            |_| true,
            &mut budget2,
            4_096,
        );
        assert!(
            matches!(res2, GroundCdclOutcome::CompleteSat { .. }),
            "lazy EPR must certify CompleteSat on 24-constant 4-var SAT instance"
        );
    }
}
