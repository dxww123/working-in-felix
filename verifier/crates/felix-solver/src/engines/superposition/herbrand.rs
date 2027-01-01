//! Bounded term-depth lazy Herbrand instantiation + CDCL(EUF) pre-pass.
//!
//! Extends finite-Herbrand EPR grounding to small single-sorted clause sets with `1..=2`
//! unary function symbols (e.g. infinite Ramsey / non-surjective injection problems like
//! `GRA081^1..GRA114^1`), incrementally expanding a bounded Herbrand term pool
//! `H = {c, f(c), f(f(c)), ...}` (`|H| = 6 -> 10 -> 14 -> 18`) inside one incremental
//! `CdclSolver` + `FoEuf` congruence-closure loop.
//!
//! Strictly refutation-only: never certifies `CompleteSat` (the true Herbrand universe is
//! infinite); every derived clause logs exact `StepOrigin::GroundInstance` / `GroundEufLemma`
//! steps replayed through `felix-kernel` (0-TCB).

use std::collections::{BTreeSet, HashMap, HashSet};

use super::avatar::{
    check_euf_conflicts, finalize_sat_unsat_proof, make_lit, CdclSolver, EufTemplate, FoEuf,
    GroundCdclOutcome, SatClauseProof, SatModelOutcome,
};
use super::calculus::{deduplicate_literals, ClauseArena, StepOrigin};
use super::cnf::RawInputClause;
use super::search::SaturationOutcome;
use super::sym_lift::{is_purely_relational_universal, LiftedLemma, SymLiftCtx};
use super::term::{ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymId, SymKind, SymTable, VarId, SORT_SET};
use crate::engines::BudgetTracker;

const MAX_HB_CLAUSES: usize = 48;
const MAX_HB_MANY_SORTED_TOTAL: usize = 96;
const MAX_HB_VARS_PER_CLAUSE: usize = 5;
const MAX_HB_CONSTS: usize = 8;
const MAX_HB_UNARY_SYMS: usize = 2;
const MAX_HB_TERM_DEPTH: usize = 2;
const MAX_HB_GROUND_DEPTH: usize = 8;
const MAX_HB_GROUND_SUBTERMS: usize = 32;
const MAX_HB_SAT_VARS: usize = 12_288;
const MAX_HB_SAT_VARS_T3: usize = 24_576;
const MAX_HB_INSTANCES: usize = 6_144;
const MAX_HB_INSTANCES_T3: usize = 16_384;
const MAX_HB_ROUNDS: usize = 1_024;
const MAX_HB_ROUNDS_T3: usize = 2_048;
const MAX_HB_NEW_PER_ROUND: usize = 96;
const MAX_HB_NEW_PER_CLAUSE: usize = 12;
const MAX_HB_BT_PER_CLAUSE: usize = 768;
const MAX_HB_BT_PER_CLAUSE_T3: usize = 2_048;
const HB_STAGES: [usize; 7] = [6, 7, 8, 9, 10, 14, 18];
const HB_STAGES_T3: [usize; 9] = [6, 7, 8, 9, 10, 14, 18, 23, 27];

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum UnaryOp {
    Sym(SymId),
    /// Higher-order curried unary application `HoApp(ground_fn, arg)` (e.g. `sk_F @ X` in TH0).
    HoApp(SymId, FoTerm),
}

impl UnaryOp {
    fn apply(&self, arg: FoTerm) -> FoTerm {
        match self {
            Self::Sym(s) => FoTerm::app(*s, vec![arg]),
            Self::HoApp(ho, f) => FoTerm::app(*ho, vec![f.clone(), arg]),
        }
    }
}

fn inspect_hb_term<G: Clone + Ord>(
    term: &FoTerm,
    depth: usize,
    max_depth: usize,
    table: &SymTable<G>,
    consts: &mut BTreeSet<SymId>,
    unary_ops: &mut BTreeSet<UnaryOp>,
    ground_subterms: &mut BTreeSet<FoTerm>,
    vars: &mut BTreeSet<VarId>,
) -> bool {
    if depth > max_depth || table.term_sort(term) != SORT_SET {
        return false;
    }
    match term {
        FoTerm::Var(v) => {
            if v.sort() != SORT_SET {
                return false;
            }
            vars.insert(*v);
            true
        }
        FoTerm::App(sym, args) => {
            let ok = match args.len() {
                0 => {
                    consts.insert(*sym);
                    consts.len() <= MAX_HB_CONSTS
                }
                1 => {
                    unary_ops.insert(UnaryOp::Sym(*sym));
                    unary_ops.len() <= MAX_HB_UNARY_SYMS
                        && inspect_hb_term(
                            &args[0],
                            depth + 1,
                            max_depth,
                            table,
                            consts,
                            unary_ops,
                            ground_subterms,
                            vars,
                        )
                }
                2 if matches!(table.kind(*sym), SymKind::HoApp) && args[0].is_ground() => {
                    unary_ops.insert(UnaryOp::HoApp(*sym, args[0].clone()));
                    unary_ops.len() <= MAX_HB_UNARY_SYMS
                        && inspect_hb_term(
                            &args[1],
                            depth + 1,
                            max_depth,
                            table,
                            consts,
                            unary_ops,
                            ground_subterms,
                            vars,
                        )
                }
                _ => false,
            };
            if ok && term.is_ground() && !args.is_empty() && ground_subterms.len() < MAX_HB_GROUND_SUBTERMS {
                ground_subterms.insert(term.clone());
            }
            ok
        }
    }
}

fn inspect_hb_clause<G: Clone + Ord>(
    lits: &[FoLit],
    table: &SymTable<G>,
    consts: &mut BTreeSet<SymId>,
    unary_ops: &mut BTreeSet<UnaryOp>,
    ground_subterms: &mut BTreeSet<FoTerm>,
) -> Option<(Vec<VarId>, bool)> {
    let is_ground_clause = lits.iter().all(|l| l.atom.is_ground());
    let max_depth = if is_ground_clause {
        MAX_HB_GROUND_DEPTH
    } else {
        MAX_HB_TERM_DEPTH
    };
    let mut vars = BTreeSet::new();
    let mut local_consts = consts.clone();
    let mut local_unary = unary_ops.clone();
    let mut local_subterms = ground_subterms.clone();
    let mut has_pred = false;
    for lit in lits {
        let ok = match &lit.atom {
            FoAtom::Pred(_, args) => {
                if !args.is_empty() {
                    has_pred = true;
                }
                args.iter().all(|a| {
                    inspect_hb_term(
                        a,
                        0,
                        max_depth,
                        table,
                        &mut local_consts,
                        &mut local_unary,
                        &mut local_subterms,
                        &mut vars,
                    )
                })
            }
            FoAtom::Eq(l, r) => {
                inspect_hb_term(
                    l,
                    0,
                    max_depth,
                    table,
                    &mut local_consts,
                    &mut local_unary,
                    &mut local_subterms,
                    &mut vars,
                ) && inspect_hb_term(
                    r,
                    0,
                    max_depth,
                    table,
                    &mut local_consts,
                    &mut local_unary,
                    &mut local_subterms,
                    &mut vars,
                )
            }
        };
        if !ok || vars.len() > MAX_HB_VARS_PER_CLAUSE {
            return None;
        }
    }
    *consts = local_consts;
    *unary_ops = local_unary;
    *ground_subterms = local_subterms;
    Some((vars.into_iter().collect(), has_pred))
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

/// Fast O(n) pre-check deciding whether `base_surviving` contains a small `SORT_SET` unary-function
/// refutation core (`1..=2` unary or curried `HoApp(ground_fn, ·)` ops + at least one predicate).
pub(super) fn is_bounded_herbrand_candidate<G: Clone + Ord>(
    inputs: &[RawInputClause],
    base_surviving: &[usize],
    table: &SymTable<G>,
) -> bool {
    let many_sorted = table.is_many_sorted();
    let max_in = if many_sorted {
        MAX_HB_MANY_SORTED_TOTAL
    } else {
        MAX_HB_CLAUSES
    };
    if base_surviving.len() < 2 || base_surviving.len() > max_in {
        return false;
    }
    let mut consts = BTreeSet::new();
    let mut unary_ops = BTreeSet::new();
    let mut ground_subterms = BTreeSet::new();
    let mut kept = 0usize;
    let mut any_nonground = false;
    let mut any_non_horn = false;
    let mut has_pred = false;
    for &idx in base_surviving {
        let lits = &inputs[idx].lits;
        match inspect_hb_clause(
            lits,
            table,
            &mut consts,
            &mut unary_ops,
            &mut ground_subterms,
        ) {
            Some((vars, cl_has_pred)) => {
                kept += 1;
                if kept > MAX_HB_CLAUSES {
                    return false;
                }
                if !vars.is_empty() {
                    any_nonground = true;
                    if lits.iter().filter(|l| l.positive).count() >= 2 {
                        any_non_horn = true;
                    }
                }
                has_pred |= cl_has_pred;
            }
            None => {
                if !many_sorted {
                    return false;
                }
            }
        }
    }
    kept >= 2 && any_nonground && any_non_horn && has_pred && !unary_ops.is_empty()
}

#[derive(Clone)]
enum HbTerm {
    Var(usize),
    Const(usize),
    Unary(usize, Box<HbTerm>),
}

enum HbAtom {
    Pred(SymId, Vec<HbTerm>),
    Eq(HbTerm, HbTerm),
}

struct HbLit {
    positive: bool,
    atom: HbAtom,
}

struct HbClause {
    parent_cid: ClauseId,
    dist: u8,
    vars: Vec<VarId>,
    /// Maximum unary-function nesting depth wrapping each variable (`0` = flat).
    var_unary_depth: Vec<usize>,
    lits: Vec<HbLit>,
    raw_lits: Vec<FoLit>,
}

fn lifted_to_hb_clause(lem: LiftedLemma) -> Option<HbClause> {
    let var_unary_depth = vec![0usize; lem.vars.len()];
    let mut lits = Vec::with_capacity(lem.lits.len());
    for lit in &lem.lits {
        let atom = match &lit.atom {
            FoAtom::Pred(p, args) => {
                let mut ha = Vec::with_capacity(args.len());
                for a in args {
                    let FoTerm::Var(v) = a else { return None };
                    ha.push(HbTerm::Var(v.index() as usize));
                }
                HbAtom::Pred(*p, ha)
            }
            FoAtom::Eq(FoTerm::Var(vl), FoTerm::Var(vr)) => {
                HbAtom::Eq(HbTerm::Var(vl.index() as usize), HbTerm::Var(vr.index() as usize))
            }
            _ => return None,
        };
        lits.push(HbLit {
            positive: lit.positive,
            atom,
        });
    }
    Some(HbClause {
        parent_cid: lem.cid,
        dist: 1,
        vars: lem.vars,
        var_unary_depth,
        lits,
        raw_lits: lem.lits,
    })
}

struct HbModel<'a> {
    term_rep: &'a [usize],
    const_to_term: &'a [Option<usize>],
    reps: &'a [usize],
    f_table: &'a [Vec<Option<usize>>],
    /// Concrete term indices `i` where at least one `f_table[fi][i]` is `Some(_)`.
    expandable: &'a [usize],
    pos_pred_sets: &'a HashMap<SymId, HashSet<Vec<usize>>>,
    pos_pred_lists: &'a HashMap<SymId, Vec<Vec<usize>>>,
}

impl HbModel<'_> {
    fn eval_term(&self, term: &HbTerm, binding: &[Option<usize>]) -> Option<Option<usize>> {
        // Returns `None` if an unbound variable was hit, `Some(None)` if the unary application
        // or deferred constant steps outside the current finite Herbrand pool `H`, or
        // `Some(Some(idx))` if inside `H`.
        match term {
            HbTerm::Var(vi) => binding[*vi].map(Some),
            HbTerm::Const(ci) => Some(self.const_to_term[*ci]),
            HbTerm::Unary(fi, inner) => match self.eval_term(inner, binding)? {
                Some(idx) => Some(self.f_table[*fi][idx]),
                None => Some(None),
            },
        }
    }

    fn eval_lit(
        &self,
        lit: &HbLit,
        binding: &[Option<usize>],
        scratch: &mut Vec<usize>,
    ) -> Option<Option<bool>> {
        // `None` = still undetermined (unbound var); `Some(None)` = stepped outside `H` (skip);
        // `Some(Some(val))` = exact truth value under `I(M)`.
        match &lit.atom {
            HbAtom::Pred(sym, args) => {
                scratch.clear();
                for a in args {
                    match self.eval_term(a, binding)? {
                        Some(idx) => scratch.push(self.term_rep[idx]),
                        None => return Some(None),
                    }
                }
                let is_true = self
                    .pos_pred_sets
                    .get(sym)
                    .is_some_and(|set| set.contains(scratch.as_slice()));
                Some(Some(is_true == lit.positive))
            }
            HbAtom::Eq(l, r) => {
                let Some(il) = self.eval_term(l, binding)? else {
                    return Some(None);
                };
                let Some(ir) = self.eval_term(r, binding)? else {
                    return Some(None);
                };
                Some(Some((self.term_rep[il] == self.term_rep[ir]) == lit.positive))
            }
        }
    }
}

/// Collect up to `max_out` distinct falsifying ground assignments of `cl` over the current
/// finite Herbrand pool `H` under `model`.
#[allow(clippy::too_many_arguments)]
fn find_falsifying_hb(
    cl: &HbClause,
    model: &HbModel<'_>,
    binding: &mut [Option<usize>],
    scratch: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
    seen_assign: &mut HashSet<Vec<usize>>,
    max_out: usize,
    bt_steps: &mut usize,
    bt_limit: usize,
) {
    if out.len() >= max_out || *bt_steps >= bt_limit {
        return;
    }
    *bt_steps += 1;

    // Evaluate every literal; prune immediately if any literal is already satisfied or out-of-pool.
    let mut best_neg_pred: Option<(usize, usize)> = None;
    for (li, lit) in cl.lits.iter().enumerate() {
        match model.eval_lit(lit, binding, scratch) {
            Some(Some(true)) | Some(None) => return,
            Some(Some(false)) => {}
            None => {
                // Priority 1: a flat negative predicate literal `¬P(v_1..v_k)` can only be
                // falsified by tuples where `P` holds in `model.pos_pred_lists`.
                if !lit.positive {
                    if let HbAtom::Pred(sym, args) = &lit.atom {
                        let all_flat = args
                            .iter()
                            .all(|a| matches!(a, HbTerm::Var(_) | HbTerm::Const(_)));
                        if all_flat {
                            let len = model.pos_pred_lists.get(sym).map_or(0, Vec::len);
                            if len == 0 {
                                return;
                            }
                            let has_unbound_unary_var = args.iter().any(|a| {
                                matches!(
                                    a,
                                    HbTerm::Var(vi)
                                        if binding[*vi].is_none() && cl.var_unary_depth[*vi] > 0
                                )
                            });
                            if !has_unbound_unary_var
                                && best_neg_pred.is_none_or(|(_, bl)| len < bl)
                            {
                                best_neg_pred = Some((li, len));
                            }
                        }
                    }
                }
            }
        }
    }

    if let Some((li, _)) = best_neg_pred {
        let HbAtom::Pred(sym, args) = &cl.lits[li].atom else {
            unreachable!();
        };
        if let Some(tuples) = model.pos_pred_lists.get(sym) {
            let mut assigned: Vec<usize> = Vec::with_capacity(args.len());
            for tup in tuples {
                if out.len() >= max_out || *bt_steps >= bt_limit {
                    return;
                }
                assigned.clear();
                let mut ok = true;
                for (a, &rep_val) in args.iter().zip(tup.iter()) {
                    match a {
                        HbTerm::Const(ci) => {
                            let Some(t_ci) = model.const_to_term[*ci] else {
                                ok = false;
                                break;
                            };
                            if model.term_rep[t_ci] != rep_val {
                                ok = false;
                                break;
                            }
                        }
                        HbTerm::Var(vi) => match binding[*vi] {
                            Some(cur) if model.term_rep[cur] != rep_val => {
                                ok = false;
                                break;
                            }
                            Some(_) => {}
                            None => {
                                binding[*vi] = Some(rep_val);
                                assigned.push(*vi);
                            }
                        },
                        HbTerm::Unary(..) => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && !assigned.is_empty() {
                    find_falsifying_hb(
                        cl,
                        model,
                        binding,
                        scratch,
                        out,
                        seen_assign,
                        max_out,
                        bt_steps,
                        bt_limit,
                    );
                }
                for &vi in &assigned {
                    binding[vi] = None;
                }
            }
            return;
        }
    }

    // Priority 2: pick first unbound variable (preferring unary-wrapped vars first so
    // out-of-pool / injectivity branches prune early!).
    let next_v = (0..binding.len())
        .filter(|&i| binding[i].is_none())
        .max_by_key(|&i| cl.var_unary_depth[i]);
    let Some(v) = next_v else {
        // Complete falsifying assignment!
        let tuple: Vec<usize> = binding.iter().map(|o| o.unwrap_or(0)).collect();
        if seen_assign.insert(tuple.clone()) {
            out.push(tuple);
        }
        return;
    };
    let domain = if cl.var_unary_depth[v] > 0 {
        model.expandable
    } else {
        model.reps
    };
    for &idx in domain {
        if out.len() >= max_out || *bt_steps >= bt_limit {
            return;
        }
        binding[v] = Some(idx);
        find_falsifying_hb(
            cl,
            model,
            binding,
            scratch,
            out,
            seen_assign,
            max_out,
            bt_steps,
            bt_limit,
        );
        binding[v] = None;
    }
}

fn expand_herbrand_pool(
    target_n: usize,
    unary_ops: &[UnaryOp],
    chain_seeds: &[(usize, usize)],
    terms: &mut Vec<FoTerm>,
    term_to_idx: &mut HashMap<FoTerm, usize>,
    f_table: &mut [Vec<Option<usize>>],
) {
    // First extend any non-surjective witness chains `c, f(c), f^2(c), ...` (from unit
    // disequations `f(X) != c`, e.g. `s(X) != z` or `F @ X != sk_z` in TH0 infinite Ramsey)
    // so extra constants or duplicate bridges never starve the canonical infinite chain!
    if !chain_seeds.is_empty() {
        let mut heads: Vec<(usize, FoTerm)> = chain_seeds
            .iter()
            .filter_map(|&(fi, ci)| terms.get(ci).map(|t| (fi, t.clone())))
            .collect();
        while terms.len() < target_n && !heads.is_empty() {
            let mut progressed = false;
            for (fi, cur) in &mut heads {
                if terms.len() >= target_n {
                    break;
                }
                // Walk along already-present chain elements until reaching the tip.
                let mut tip = cur.clone();
                let mut steps = 0usize;
                while steps <= target_n {
                    let next = unary_ops[*fi].apply(tip.clone());
                    if term_to_idx.contains_key(&next) {
                        tip = next;
                        steps += 1;
                    } else {
                        let idx = terms.len();
                        terms.push(next.clone());
                        term_to_idx.insert(next.clone(), idx);
                        *cur = next;
                        progressed = true;
                        break;
                    }
                }
            }
            if !progressed {
                break;
            }
        }
    }
    let mut scan = 0usize;
    while terms.len() < target_n && scan < terms.len() {
        let base = terms[scan].clone();
        for op in unary_ops {
            if terms.len() >= target_n {
                break;
            }
            let cand = op.apply(base.clone());
            if !term_to_idx.contains_key(&cand) {
                let idx = terms.len();
                terms.push(cand.clone());
                term_to_idx.insert(cand, idx);
            }
        }
        scan += 1;
    }
    let n = terms.len();
    for (fi, op) in unary_ops.iter().enumerate() {
        f_table[fi].resize(n, None);
        for i in 0..n {
            if f_table[fi][i].is_none() {
                let app = op.apply(terms[i].clone());
                if let Some(&j) = term_to_idx.get(&app) {
                    f_table[fi][i] = Some(j);
                }
            }
        }
    }
}

/// Refute small unary-function problems over iteratively deepened Herbrand term pools
/// (`|H| = 6 -> 10 -> 14 -> 18`) using incremental 2WL CDCL + Ground EUF (`DPLL(T)`).
/// Supports both direct FO unary functions `s(X)` and curried TH0 functions `HoApp(sk_F, X)`.
pub(super) fn run_bounded_herbrand_pass<G: Clone + Ord>(
    inputs: &[RawInputClause],
    base_surviving: &[usize],
    table: &SymTable<G>,
    budget: &mut BudgetTracker,
    pass_work_cap: usize,
) -> GroundCdclOutcome {
    let unknown_0 = GroundCdclOutcome::Unknown {
        work_used: 0,
        clauses_generated: 0,
    };
    let many_sorted = table.is_many_sorted();
    let max_in = if many_sorted {
        MAX_HB_MANY_SORTED_TOTAL
    } else {
        MAX_HB_CLAUSES
    };
    if base_surviving.len() < 2
        || base_surviving.len() > max_in
        || pass_work_cap < 8
        || budget.max_clauses() < 64
    {
        return unknown_0;
    }

    let mut consts: BTreeSet<SymId> = BTreeSet::new();
    let mut unary_set: BTreeSet<UnaryOp> = BTreeSet::new();
    let mut ground_subterms: BTreeSet<FoTerm> = BTreeSet::new();
    let mut kept_clauses: Vec<(usize, Vec<VarId>)> = Vec::with_capacity(base_surviving.len());
    let mut has_pred = false;
    let mut any_nonground = false;
    let mut any_non_horn = false;

    for &idx in base_surviving {
        let lits = &inputs[idx].lits;
        match inspect_hb_clause(
            lits,
            table,
            &mut consts,
            &mut unary_set,
            &mut ground_subterms,
        ) {
            Some((vars, cl_has_pred)) => {
                if kept_clauses.len() >= MAX_HB_CLAUSES {
                    return unknown_0;
                }
                if !vars.is_empty() {
                    any_nonground = true;
                    if lits.iter().filter(|l| l.positive).count() >= 2 {
                        any_non_horn = true;
                    }
                }
                has_pred |= cl_has_pred;
                kept_clauses.push((idx, vars));
            }
            None => {
                if !many_sorted {
                    return unknown_0;
                }
            }
        }
    }
    if kept_clauses.len() < 2
        || !any_nonground
        || !any_non_horn
        || !has_pred
        || unary_set.is_empty()
    {
        return unknown_0;
    }
    if consts.is_empty() {
        consts.insert(table.empty_set_sym);
    }

    let unary_ops: Vec<UnaryOp> = unary_set.into_iter().collect();
    let unary_to_idx: HashMap<UnaryOp, usize> = unary_ops
        .iter()
        .enumerate()
        .map(|(i, op)| (op.clone(), i))
        .collect();
    let const_syms: Vec<SymId> = consts.into_iter().collect();
    let sym_to_cidx: HashMap<SymId, usize> = const_syms
        .iter()
        .enumerate()
        .map(|(i, &s)| (s, i))
        .collect();
    let mut terms: Vec<FoTerm> = Vec::new();
    let mut term_to_idx: HashMap<FoTerm, usize> = HashMap::new();
    let mut sorted_ground: Vec<FoTerm> = ground_subterms.into_iter().collect();
    sorted_ground.sort_by(|a, b| (a.weight(), a).cmp(&(b.weight(), b)));
    let mut f_table: Vec<Vec<Option<usize>>> = vec![Vec::new(); unary_ops.len()];
    let mut stage_ix = 0usize;

    let mut has_eq = false;
    let mut arena = ClauseArena::new();
    let mut ho_app_syms: std::collections::HashSet<SymId> = std::collections::HashSet::new();
    let mut prop_true_sym: Option<SymId> = None;
    for i in 0..table.len() {
        let sid = SymId(i as u32);
        match table.kind(sid) {
            SymKind::HoApp => {
                ho_app_syms.insert(sid);
            }
            SymKind::PropTrue => prop_true_sym = Some(sid),
            _ => {}
        }
    }
    let mut lift_ctx = SymLiftCtx::with_ho_syms(ho_app_syms, prop_true_sym);
    if budget.is_tier2() {
        lift_ctx.enable_deep_limits();
    }
    let mut ground_inps: Vec<ClauseId> = Vec::new();
    let mut ng_clauses: Vec<HbClause> = Vec::new();

    fn convert_hb_term<G: Clone + Ord>(
        t: &FoTerm,
        depth: usize,
        table: &SymTable<G>,
        var_to_local: &HashMap<VarId, usize>,
        sym_to_cidx: &HashMap<SymId, usize>,
        unary_to_idx: &HashMap<UnaryOp, usize>,
        var_unary_depth: &mut [usize],
    ) -> Option<HbTerm> {
        match t {
            FoTerm::Var(v) => {
                let vi = *var_to_local.get(v)?;
                var_unary_depth[vi] = var_unary_depth[vi].max(depth);
                Some(HbTerm::Var(vi))
            }
            FoTerm::App(s, args) if args.is_empty() => sym_to_cidx.get(s).copied().map(HbTerm::Const),
            FoTerm::App(s, args) if args.len() == 1 => {
                let fi = *unary_to_idx.get(&UnaryOp::Sym(*s))?;
                let inner = convert_hb_term(
                    &args[0],
                    depth + 1,
                    table,
                    var_to_local,
                    sym_to_cidx,
                    unary_to_idx,
                    var_unary_depth,
                )?;
                Some(HbTerm::Unary(fi, Box::new(inner)))
            }
            FoTerm::App(s, args)
                if args.len() == 2
                    && matches!(table.kind(*s), SymKind::HoApp)
                    && args[0].is_ground() =>
            {
                let fi = *unary_to_idx.get(&UnaryOp::HoApp(*s, args[0].clone()))?;
                let inner = convert_hb_term(
                    &args[1],
                    depth + 1,
                    table,
                    var_to_local,
                    sym_to_cidx,
                    unary_to_idx,
                    var_unary_depth,
                )?;
                Some(HbTerm::Unary(fi, Box::new(inner)))
            }
            _ => None,
        }
    }

    for (inp_idx, vars) in kept_clauses {
        let inp = &inputs[inp_idx];
        let dist = if inp.meta.is_conjecture { 0 } else { 1 };
        let parent_cid = arena.alloc(inp.lits.clone(), StepOrigin::Input(inp.meta.clone()), 0, dist);
        for lit in &inp.lits {
            if matches!(lit.atom, FoAtom::Eq(_, _)) {
                has_eq = true;
            }
        }
        if vars.is_empty() {
            let cid = deduplicate_literals(parent_cid, &mut arena);
            ground_inps.push(cid);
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
            let mut var_unary_depth = vec![0usize; vars.len()];
            let mut lits = Vec::with_capacity(inp.lits.len());
            for lit in &inp.lits {
                let atom = match &lit.atom {
                    FoAtom::Pred(p, args) => {
                        let Some(ha) = args
                            .iter()
                            .map(|a| {
                                convert_hb_term(
                                    a,
                                    0,
                                    table,
                                    &var_to_local,
                                    &sym_to_cidx,
                                    &unary_to_idx,
                                    &mut var_unary_depth,
                                )
                            })
                            .collect::<Option<Vec<_>>>()
                        else {
                            return unknown_0;
                        };
                        HbAtom::Pred(*p, ha)
                    }
                    FoAtom::Eq(l, r) => {
                        let (Some(hl), Some(hr)) = (
                            convert_hb_term(
                                l,
                                0,
                                table,
                                &var_to_local,
                                &sym_to_cidx,
                                &unary_to_idx,
                                &mut var_unary_depth,
                            ),
                            convert_hb_term(
                                r,
                                0,
                                table,
                                &var_to_local,
                                &sym_to_cidx,
                                &unary_to_idx,
                                &mut var_unary_depth,
                            ),
                        ) else {
                            return unknown_0;
                        };
                        HbAtom::Eq(hl, hr)
                    }
                };
                lits.push(HbLit {
                    positive: lit.positive,
                    atom,
                });
            }
            ng_clauses.push(HbClause {
                parent_cid,
                dist,
                vars,
                var_unary_depth,
                lits,
                raw_lits: inp.lits.clone(),
            });
        }
    }
    let is_cc_safe = |s: SymId| table.is_cc_safe(s);

    if ng_clauses.is_empty() {
        return unknown_0;
    }

    // Detect non-surjective chain witnesses (`op(X) != c` or `c != op(X)`).
    // When present, Stage 0 focuses EXCLUSIVELY on the canonical infinite chain
    // `c, op(c), ..., op^5(c)` (6 terms!) so irrelevant constants/subterms from unfolded TH0
    // definitions never dilute the Ramsey/Herbrand domain! Stage 1+ merges all remaining
    // constants and ground subterms back in for completeness across mixed theories.
    let mut chain_seeds: Vec<(usize, usize)> = Vec::new();
    for cl in &ng_clauses {
        if cl.lits.len() == 1 && !cl.lits[0].positive {
            if let HbAtom::Eq(l, r) = &cl.lits[0].atom {
                let pair = match (l, r) {
                    (HbTerm::Unary(fi, inner), HbTerm::Const(ci))
                    | (HbTerm::Const(ci), HbTerm::Unary(fi, inner))
                        if matches!(inner.as_ref(), HbTerm::Var(_)) =>
                    {
                        Some((*fi, *ci))
                    }
                    _ => None,
                };
                if let Some(p) = pair {
                    // Keep at most one canonical witness seed per unary op `fi` so duplicate
                    // Skolems (`F(X) != sk1`, `F(X) != sk2`, ...) never fragment the chain budget!
                    if !chain_seeds.iter().any(|&(f, _)| f == p.0) {
                        chain_seeds.push(p);
                    }
                }
            }
        }
    }
    let mut deferred_terms: Vec<FoTerm> = Vec::new();
    let mut chain_term_seeds: Vec<(usize, usize)> = Vec::new();
    if !chain_seeds.is_empty() {
        for &(fi, ci) in &chain_seeds {
            let ct = FoTerm::constant(const_syms[ci]);
            let tidx = if let Some(&ix) = term_to_idx.get(&ct) {
                ix
            } else {
                let ix = terms.len();
                terms.push(ct.clone());
                term_to_idx.insert(ct, ix);
                ix
            };
            chain_term_seeds.push((fi, tidx));
        }
        for &cs in &const_syms {
            let ct = FoTerm::constant(cs);
            if !term_to_idx.contains_key(&ct) {
                deferred_terms.push(ct);
            }
        }
        deferred_terms.extend(sorted_ground);
    } else {
        for &cs in &const_syms {
            let ct = FoTerm::constant(cs);
            if !term_to_idx.contains_key(&ct) {
                let ix = terms.len();
                terms.push(ct.clone());
                term_to_idx.insert(ct, ix);
            }
        }
        for gt in sorted_ground {
            if !term_to_idx.contains_key(&gt) {
                let ix = terms.len();
                terms.push(gt.clone());
                term_to_idx.insert(gt, ix);
            }
        }
    }
    let mut const_to_term: Vec<Option<usize>> = const_syms
        .iter()
        .map(|&cs| term_to_idx.get(&FoTerm::constant(cs)).copied())
        .collect();
    let tier3 = budget.is_tier3();
    let hb_stages: &[usize] = if tier3 { &HB_STAGES_T3 } else { &HB_STAGES };
    let max_sat_vars = if tier3 {
        MAX_HB_SAT_VARS_T3
    } else {
        MAX_HB_SAT_VARS
    };
    let max_instances = if tier3 {
        MAX_HB_INSTANCES_T3
    } else {
        MAX_HB_INSTANCES
    };
    let max_rounds = if tier3 { MAX_HB_ROUNDS_T3 } else { MAX_HB_ROUNDS };
    let max_bt_per_clause = if tier3 {
        MAX_HB_BT_PER_CLAUSE_T3
    } else {
        MAX_HB_BT_PER_CLAUSE
    };
    let max_confl_round = if tier3 { 8_000 } else { 2_000 };
    expand_herbrand_pool(
        hb_stages[stage_ix].max(terms.len()),
        &unary_ops,
        &chain_term_seeds,
        &mut terms,
        &mut term_to_idx,
        &mut f_table,
    );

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
    if !charge(&mut work_used, 1, budget) {
        return unknown_0;
    }

    let inst_cap = (budget.max_clauses() / 2).min(max_instances);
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
        if var_atoms.len() >= max_sat_vars {
            return Ok(None);
        }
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
                if let Err(root) =
                    sat.add_clause_dynamic(unit_lits, SatClauseProof::EufLemma(refl_cid))
                {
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

    enum AddInst {
        Added,
        DuplicateOrTaut,
        SaturatedCap,
        Unsat(usize),
    }

    #[allow(clippy::too_many_arguments)]
    let add_ground_instance = |cl: &HbClause,
                               subst: FoSubst,
                               sat: &mut CdclSolver,
                               arena: &mut ClauseArena,
                               atom_to_var: &mut HashMap<FoAtom, usize>,
                               var_atoms: &mut Vec<FoAtom>,
                               seen_sat_clauses: &mut HashSet<Vec<u32>>,
                               lift_ctx: &mut SymLiftCtx,
                               euf_eq_count: &mut usize,
                               euf_dirty: &mut bool,
                               instances_added: &mut usize|
     -> AddInst {
        if *instances_added >= inst_cap {
            return AddInst::SaturatedCap;
        }
        let raw_g_lits: Vec<FoLit> = cl
            .raw_lits
            .iter()
            .map(|l| subst.apply_lit(l))
            .collect();
        if is_tautology_lits(&raw_g_lits) {
            return AddInst::DuplicateOrTaut;
        }
        let eff_lits = lift_ctx.preview_stripped_lits(cl.parent_cid, &raw_g_lits);
        let mut sat_lits = Vec::with_capacity(eff_lits.len());
        for l in &eff_lits {
            match intern_atom(
                &l.atom,
                sat,
                arena,
                atom_to_var,
                var_atoms,
                seen_sat_clauses,
                euf_eq_count,
                euf_dirty,
            ) {
                Err(root) => return AddInst::Unsat(root),
                Ok(None) => return AddInst::SaturatedCap,
                Ok(Some(v)) => sat_lits.push(make_lit(v, l.positive)),
            }
        }
        sat_lits.sort_unstable();
        sat_lits.dedup();
        if !seen_sat_clauses.insert(sat_lits.clone()) {
            return AddInst::DuplicateOrTaut;
        }
        let cid = lift_ctx.alloc_ground_instance_stripped(
            cl.parent_cid,
            cl.dist,
            subst,
            raw_g_lits,
            arena,
        );
        *instances_added += 1;
        match sat.add_clause_dynamic(sat_lits, SatClauseProof::Input(cid)) {
            Ok(_) => AddInst::Added,
            Err(root) => AddInst::Unsat(root),
        }
    };

    // Seed ground input clauses.
    let mut seed_credit = 0usize;
    for cid in ground_inps {
        seed_credit += 1;
        if seed_credit >= 16 {
            seed_credit = 0;
            if !charge(&mut work_used, 1, budget) {
                return GroundCdclOutcome::Unknown {
                    work_used,
                    clauses_generated: instances_added,
                };
            }
        }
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

    let lift_max_arena = budget.max_clauses().saturating_mul(2).max(16_384);

    // Seed all 1-variable clauses (`F(X) != z0`, `~r(X,X)`) AND 2-variable pure-equality
    // injectivity clauses (`F(X) != F(Y) | X = Y`) over the current pool, then harvest all
    // level-0 derived disequalities `u != v` directly into `lift_ctx.l0_diseq_units`!
    #[allow(clippy::too_many_arguments)]
    let seed_unary_clauses = |ng_clauses: &[HbClause],
                              terms: &[FoTerm],
                              f_table: &[Vec<Option<usize>>],
                              sat: &mut CdclSolver,
                              arena: &mut ClauseArena,
                              atom_to_var: &mut HashMap<FoAtom, usize>,
                              var_atoms: &mut Vec<FoAtom>,
                              seen_sat_clauses: &mut HashSet<Vec<u32>>,
                              lift_ctx: &mut SymLiftCtx,
                              euf_eq_count: &mut usize,
                              euf_dirty: &mut bool,
                              instances_added: &mut usize,
                              work_used: &mut usize,
                              budget: &mut BudgetTracker|
     -> Result<bool, usize> {
        let mut any = false;
        let mut seeded = 0usize;
        for cl in ng_clauses {
            if cl.vars.len() == 1 {
                for i in 0..terms.len() {
                    if cl.var_unary_depth[0] > 0 && !f_table.iter().any(|row| row[i].is_some()) {
                        continue;
                    }
                    seeded += 1;
                    if seeded >= 16 {
                        seeded = 0;
                        if !charge(work_used, 1, budget) {
                            return Ok(any);
                        }
                    }
                    let mut subst = FoSubst::new();
                    subst.bind(cl.vars[0], terms[i].clone());
                    match add_ground_instance(
                        cl,
                        subst,
                        sat,
                        arena,
                        atom_to_var,
                        var_atoms,
                        seen_sat_clauses,
                        lift_ctx,
                        euf_eq_count,
                        euf_dirty,
                        instances_added,
                    ) {
                        AddInst::Added => any = true,
                        AddInst::DuplicateOrTaut => {}
                        AddInst::SaturatedCap => return Ok(any),
                        AddInst::Unsat(root) => return Err(root),
                    }
                }
            } else if cl.vars.len() == 2
                && cl.lits.len() == 2
                && terms.len() <= 24
                && cl.lits.iter().all(|l| matches!(l.atom, HbAtom::Eq(..)))
                && cl.var_unary_depth[0] > 0
                && cl.var_unary_depth[1] > 0
            {
                // Seed 2-var pure-equality injectivity axioms (`f(X) != f(Y) | X = Y`) over
                // expandable pairs `i < j` so all `f^i(z) != f^j(z)` derive at decision level 0!
                for i in 0..terms.len() {
                    if !f_table.iter().any(|row| row[i].is_some()) {
                        continue;
                    }
                    for j in (i + 1)..terms.len() {
                        if !f_table.iter().any(|row| row[j].is_some()) {
                            continue;
                        }
                        seeded += 1;
                        if seeded >= 16 {
                            seeded = 0;
                            if !charge(work_used, 1, budget) {
                                return Ok(any);
                            }
                        }
                        let mut subst = FoSubst::new();
                        subst.bind(cl.vars[0], terms[i].clone());
                        subst.bind(cl.vars[1], terms[j].clone());
                        match add_ground_instance(
                            cl,
                            subst,
                            sat,
                            arena,
                            atom_to_var,
                            var_atoms,
                            seen_sat_clauses,
                            lift_ctx,
                            euf_eq_count,
                            euf_dirty,
                            instances_added,
                        ) {
                            AddInst::Added => any = true,
                            AddInst::DuplicateOrTaut => {}
                            AddInst::SaturatedCap => return Ok(any),
                            AddInst::Unsat(root) => return Err(root),
                        }
                    }
                }
            }
        }
        sat.harvest_l0_diseq_units(
            var_atoms,
            arena,
            &mut lift_ctx.l0_diseq_units,
            lift_max_arena,
        );
        Ok(any)
    };

    if let Err(root) = seed_unary_clauses(
        &ng_clauses,
        &terms,
        &f_table,
        &mut sat,
        &mut arena,
        &mut atom_to_var,
        &mut var_atoms,
        &mut seen_sat_clauses,
        &mut lift_ctx,
        &mut euf_eq_count,
        &mut euf_dirty,
        &mut instances_added,
        &mut work_used,
        budget,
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

    let mut cursor = 0usize;
    let mut eval_scratch: Vec<usize> = Vec::new();
    let mut bt_credit = 0usize;
    let mut lift_chunk_confl = 16usize;
    for _round in 0..max_rounds {
        let rem_work = pass_work_cap
            .saturating_sub(work_used)
            .min(budget.remaining_work());
        let rem_clauses = budget.max_clauses().saturating_sub(sat.clauses.len());
        let max_confl = rem_work
            .saturating_mul(4)
            .min(rem_clauses)
            .min(max_confl_round);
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
                        if let Some(hb_cl) = lifted_to_hb_clause(lem) {
                            // Eagerly seed up to 12 canonical symmetry-breaking instances of
                            // newly lifted Ramsey lemmas directly into CDCL during conflict storms.
                            if (1..=3).contains(&hb_cl.vars.len()) && terms.len() <= 32 {
                                let k = hb_cl.vars.len();
                                let n_t = terms.len();
                                let mut seeded_cnt = 0usize;
                                let mut tup = vec![0usize; k];
                                let mut done = n_t == 0;
                                while !done && seeded_cnt < 12 && instances_added < inst_cap {
                                    let sym_ok =
                                        sym_pairs.iter().all(|&(a, b)| tup[a] < tup[b]);
                                    if sym_ok {
                                        let mut subst = FoSubst::new();
                                        for (vi, &var) in hb_cl.vars.iter().enumerate() {
                                            subst.bind(var, terms[tup[vi]].clone());
                                        }
                                        match add_ground_instance(
                                            &hb_cl,
                                            subst,
                                            &mut sat,
                                            &mut arena,
                                            &mut atom_to_var,
                                            &mut var_atoms,
                                            &mut seen_sat_clauses,
                                            &mut lift_ctx,
                                            &mut euf_eq_count,
                                            &mut euf_dirty,
                                            &mut instances_added,
                                        ) {
                                            AddInst::Added => seeded_cnt += 1,
                                            AddInst::DuplicateOrTaut => {}
                                            AddInst::SaturatedCap => break,
                                            AddInst::Unsat(root) => {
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
                                    let mut pos = k;
                                    while pos > 0 {
                                        pos -= 1;
                                        tup[pos] += 1;
                                        if tup[pos] < n_t {
                                            break;
                                        }
                                        tup[pos] = 0;
                                        if pos == 0 {
                                            done = true;
                                        }
                                    }
                                }
                            }
                            ng_clauses.push(hb_cl);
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
                        if let Some(hb_cl) = lifted_to_hb_clause(lem) {
                            ng_clauses.push(hb_cl);
                        }
                    }
                }
            }
        }

        // Check EUF congruence closure over the current SAT model first.
        if has_eq && euf_eq_count > 0 && !euf_disabled {
            if euf_dirty {
                euf_dirty = false;
                if !charge(&mut work_used, (var_atoms.len() / 64).max(1), budget) {
                    return GroundCdclOutcome::Unknown {
                        work_used,
                        clauses_generated: instances_added,
                    };
                }
                if let Some(tpl) = EufTemplate::try_build(&var_atoms, &is_cc_safe, 8_192, 32_768) {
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
                        if let Err(root) =
                            sat.add_clause_dynamic(sat_lits, SatClauseProof::EufLemma(lemma_cid))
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

        // Build quotient model over current bounded Herbrand term pool `terms`.
        let t_len = terms.len();
        let mut term_rep: Vec<usize> = (0..t_len).collect();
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
                    if let FoAtom::Eq(l, r) = atom {
                        if let (Some(&il), Some(&ir)) = (term_to_idx.get(l), term_to_idx.get(r)) {
                            let rl = uf_find(&mut term_rep, il);
                            let rr = uf_find(&mut term_rep, ir);
                            if rl != rr {
                                let (lo, hi) = if rl < rr { (rl, rr) } else { (rr, rl) };
                                term_rep[hi] = lo;
                            }
                        }
                    }
                }
            }
            for i in 0..t_len {
                term_rep[i] = uf_find(&mut term_rep, i);
            }
        }
        let mut reps: Vec<usize> = Vec::with_capacity(t_len);
        let mut expandable: Vec<usize> = Vec::with_capacity(t_len);
        for i in 0..t_len {
            if term_rep[i] == i {
                reps.push(i);
            }
            if f_table.iter().any(|row| row[i].is_some()) {
                expandable.push(i);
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
                        if let Some(&ti) = term_to_idx.get(a) {
                            tup.push(term_rep[ti]);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok && pos_pred_sets.entry(*sym).or_default().insert(tup.clone()) {
                        pos_pred_lists.entry(*sym).or_default().push(tup);
                    }
                }
            }
        }
        let model = HbModel {
            term_rep: &term_rep,
            const_to_term: &const_to_term,
            reps: &reps,
            f_table: &f_table,
            expandable: &expandable,
            pos_pred_sets: &pos_pred_sets,
            pos_pred_lists: &pos_pred_lists,
        };

        let n_ng = ng_clauses.len();
        let mut added_this_round = 0usize;
        let mut steps_run = 0usize;
        for step in 0..n_ng {
            if added_this_round >= MAX_HB_NEW_PER_ROUND || instances_added >= inst_cap {
                break;
            }
            steps_run += 1;
            let ci = (cursor + step) % n_ng;
            let cl = &ng_clauses[ci];
            let mut binding = vec![None; cl.vars.len()];
            let mut found_assigns: Vec<Vec<usize>> = Vec::new();
            let mut seen_assign: HashSet<Vec<usize>> = HashSet::new();
            let mut bt_steps = 0usize;
            find_falsifying_hb(
                cl,
                &model,
                &mut binding,
                &mut eval_scratch,
                &mut found_assigns,
                &mut seen_assign,
                MAX_HB_NEW_PER_CLAUSE,
                &mut bt_steps,
                max_bt_per_clause,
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
            for assign in found_assigns {
                if added_this_round >= MAX_HB_NEW_PER_ROUND || instances_added >= inst_cap {
                    break;
                }
                let mut subst = FoSubst::new();
                for (&var, &t_idx) in cl.vars.iter().zip(assign.iter()) {
                    subst.bind(var, terms[t_idx].clone());
                }
                match add_ground_instance(
                    cl,
                    subst,
                    &mut sat,
                    &mut arena,
                    &mut atom_to_var,
                    &mut var_atoms,
                    &mut seen_sat_clauses,
                    &mut lift_ctx,
                    &mut euf_eq_count,
                    &mut euf_dirty,
                    &mut instances_added,
                ) {
                    AddInst::Added => added_this_round += 1,
                    AddInst::DuplicateOrTaut => {}
                    AddInst::SaturatedCap => {
                        return GroundCdclOutcome::Unknown {
                            work_used,
                            clauses_generated: instances_added,
                        };
                    }
                    AddInst::Unsat(root) => {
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
        cursor = (cursor + steps_run.max(1)) % n_ng;
        if added_this_round == 0 {
            // Current finite pool `H` is satisfied -> expand `H` to next stage if any remain!
            if stage_ix + 1 < hb_stages.len() {
                stage_ix += 1;
                let prev_len = terms.len();
                if stage_ix == 1 && !deferred_terms.is_empty() {
                    for dt in std::mem::take(&mut deferred_terms) {
                        if !term_to_idx.contains_key(&dt) {
                            let ix = terms.len();
                            terms.push(dt.clone());
                            term_to_idx.insert(dt, ix);
                        }
                    }
                    for (ci, &cs) in const_syms.iter().enumerate() {
                        if const_to_term[ci].is_none() {
                            const_to_term[ci] = term_to_idx.get(&FoTerm::constant(cs)).copied();
                        }
                    }
                }
                let next_target = hb_stages[stage_ix].max(terms.len() + 1).min(48);
                expand_herbrand_pool(
                    next_target,
                    &unary_ops,
                    &chain_term_seeds,
                    &mut terms,
                    &mut term_to_idx,
                    &mut f_table,
                );
                if terms.len() > prev_len {
                    match seed_unary_clauses(
                        &ng_clauses,
                        &terms,
                        &f_table,
                        &mut sat,
                        &mut arena,
                        &mut atom_to_var,
                        &mut var_atoms,
                        &mut seen_sat_clauses,
                        &mut lift_ctx,
                        &mut euf_eq_count,
                        &mut euf_dirty,
                        &mut instances_added,
                        &mut work_used,
                        budget,
                    ) {
                        Ok(_) => continue,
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
                    }
                }
            }
            // Refutation-only: never certify CompleteSat on infinite Herbrand universe!
            return GroundCdclOutcome::Unknown {
                work_used,
                clauses_generated: instances_added,
            };
        }
    }

    GroundCdclOutcome::Unknown {
        work_used,
        clauses_generated: instances_added,
    }
}
