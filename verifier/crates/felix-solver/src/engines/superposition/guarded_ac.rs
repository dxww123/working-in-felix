//! Structural Guarded AC / Abelian-Group / Carrier-Indexed Group Normalizer (Tier-2 only).
//!
//! Purely structural (ZERO hardcoded symbol names, pure `std`, `#![forbid(unsafe_code)]`):
//! detects guarded associative (+ optional commutative / identity / inverse / distributivity)
//! binary operations directly from input clause shapes, unfolds acyclic ground definitions,
//! normalizes ground terms via guarded associativity, sorting, and inverse/identity
//! cancellation (or bounded guarded-assoc BFS when no closure axiom is present), and emits
//! every step as ordinary `StepOrigin::Resolution`, `StepOrigin::Demodulation`, and
//! `StepOrigin::EqualityResolution` clauses that replay 100% natively through `felix-kernel`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use super::calculus::{binary_resolve_inferences, ClauseArena, StepOrigin};
use super::cnf::RawInputClause;
use super::search::{
    resolve_clause_with_signed_units_partial, resolve_horn_with_ground_units,
    seed_horn_guard_and_eq_units, SaturationOutcome,
};
use super::term::{ClauseId, FoAtom, FoSubst, FoTerm, SymId, SymTable, VarId};
use crate::engines::BudgetTracker;

const MAX_UNFOLD_STEPS: usize = 48;
const MAX_NORM_WEIGHT: usize = 256;
const MAX_NORM_STEPS_PER_TERM: usize = 320;
const MAX_BFS_STATES: usize = 96;

/// Binary operation representation: direct `op(a, b)`, carrier-indexed
/// `app(op_fn(S), pair(a, b))`, or structure-parameterized `op(S, a, b)`.
#[derive(Clone, Debug)]
enum BinOpShape {
    Direct {
        op: SymId,
    },
    Carrier {
        app: SymId,
        op_term: FoTerm,
        pair: SymId,
    },
    ParamDirect {
        op: SymId,
        param: FoTerm,
    },
}

impl BinOpShape {
    fn match_op<'a>(&self, t: &'a FoTerm) -> Option<(&'a FoTerm, &'a FoTerm)> {
        match self {
            BinOpShape::Direct { op } => {
                if let FoTerm::App(s, args) = t {
                    if *s == *op && args.len() == 2 {
                        return Some((&args[0], &args[1]));
                    }
                }
                None
            }
            BinOpShape::Carrier { app, op_term, pair } => {
                if let FoTerm::App(s, args) = t {
                    if *s == *app && args.len() == 2 && args[0] == *op_term {
                        if let FoTerm::App(ps, pargs) = &args[1] {
                            if *ps == *pair && pargs.len() == 2 {
                                return Some((&pargs[0], &pargs[1]));
                            }
                        }
                    }
                }
                None
            }
            BinOpShape::ParamDirect { op, param } => {
                if let FoTerm::App(s, args) = t {
                    if *s == *op && args.len() == 3 && args[0] == *param {
                        return Some((&args[1], &args[2]));
                    }
                }
                None
            }
        }
    }

    fn build(&self, a: FoTerm, b: FoTerm) -> FoTerm {
        match self {
            BinOpShape::Direct { op } => FoTerm::app(*op, [a, b]),
            BinOpShape::Carrier { app, op_term, pair } => {
                FoTerm::app(*app, [op_term.clone(), FoTerm::app(*pair, [a, b])])
            }
            BinOpShape::ParamDirect { op, param } => FoTerm::app(*op, [param.clone(), a, b]),
        }
    }
}

/// Guard shape: either unary `G(x)` or binary `in(x, carrier)`.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum GuardShape {
    Unary(SymId),
    Binary { pred: SymId, carrier: FoTerm },
}

impl GuardShape {
    fn match_guard_arg<'a>(&self, atom: &'a FoAtom) -> Option<&'a FoTerm> {
        match (self, atom) {
            (GuardShape::Unary(g), FoAtom::Pred(p, args)) if *p == *g && args.len() == 1 => {
                Some(&args[0])
            }
            (GuardShape::Binary { pred, carrier }, FoAtom::Pred(p, args))
                if *p == *pred && args.len() == 2 && args[1] == *carrier =>
            {
                Some(&args[0])
            }
            _ => None,
        }
    }
}

/// A detected guarded algebraic structure (direct or carrier-instantiated).
struct GuardedAlgebra {
    op: BinOpShape,
    guard: GuardShape,
    /// `~G(X) | ~G(Y) | ~G(Z) | (X+Y)+Z = X+(Y+Z)` (or reversed).
    assoc_cid: ClauseId,
    /// Order of the 3 variable slots `(x, y, z)` in `assoc_cid`'s negative guards.
    assoc_guard_order: [usize; 3],
    /// `true` if `assoc_cid` has `X + (Y + Z)` on LHS (`l_to_r = true` means `X+(Y+Z) -> (X+Y)+Z`).
    assoc_lhs_is_right: bool,

    /// Optional `~G(X) | ~G(Y) | G(X+Y)`.
    closure_cid: Option<(ClauseId, [usize; 2])>,
    /// Optional `~G(X) | ~G(Y) | X+Y = Y+X`.
    comm_cid: Option<(ClauseId, [usize; 2])>,

    /// Optional identity constant `e` and left/right identity axioms.
    id_term: Option<FoTerm>,
    left_id_cid: Option<(ClauseId, bool)>,  // (cid, lhs_is_op)
    right_id_cid: Option<(ClauseId, bool)>, // (cid, lhs_is_op)

    /// Optional unary inverse `neg(x)` and companion axioms.
    neg_sym: Option<SymId>,
    neg_closure_cid: Option<ClauseId>,
    left_inv_cid: Option<(ClauseId, bool)>, // (cid, lhs_is_op)
    right_inv_cid: Option<(ClauseId, bool)>, // (cid, lhs_is_op)
    /// `~G(X) | ~G(Y) | neg(X+Y) = neg(X)+neg(Y)` (or swapped `neg(Y)+neg(X)`).
    neg_dist_cid: Option<(ClauseId, [usize; 2], bool, bool)>, // (cid, order, lhs_is_neg_op, anti_hom)

    /// Ground unit equalities `op(a, b) = e` (for groups without unary `neg` axiom!).
    ground_inv_pairs: Vec<(FoTerm, FoTerm, ClauseId, bool)>, // (a, b, cid, lhs_is_op)
}

/// Extract a direct guarded associativity clause `~G(X) | ~G(Y) | ~G(Z) | eq`.
fn match_direct_assoc(cl: &super::calculus::FoClause) -> Option<(SymId, SymId, [usize; 3], bool)> {
    if cl.lits.len() != 4 {
        return None;
    }
    let pos_idx = cl.lits.iter().position(|l| l.positive)?;
    if cl.lits.iter().filter(|l| l.positive).count() != 1 {
        return None;
    }
    let FoAtom::Eq(l, r) = &cl.lits[pos_idx].atom else {
        return None;
    };
    let check_lr = |right_nested: &FoTerm, left_nested: &FoTerm| -> Option<(SymId, [VarId; 3])> {
        let FoTerm::App(op, ra) = right_nested else {
            return None;
        };
        let FoTerm::App(op2, la) = left_nested else {
            return None;
        };
        if op != op2 || ra.len() != 2 || la.len() != 2 {
            return None;
        }
        let FoTerm::Var(x) = ra[0] else { return None };
        let FoTerm::App(op3, r_in) = &ra[1] else {
            return None;
        };
        if op3 != op || r_in.len() != 2 {
            return None;
        }
        let (FoTerm::Var(y), FoTerm::Var(z)) = (&r_in[0], &r_in[1]) else {
            return None;
        };
        let FoTerm::App(op4, l_in) = &la[0] else {
            return None;
        };
        if op4 != op || l_in.len() != 2 {
            return None;
        }
        if l_in[0] != FoTerm::Var(x) || l_in[1] != FoTerm::Var(*y) || la[1] != FoTerm::Var(*z) {
            return None;
        }
        if x == *y || x == *z || y == z {
            return None;
        }
        Some((*op, [x, *y, *z]))
    };
    let (op, vars, lhs_is_right) = if let Some((op, vs)) = check_lr(l, r) {
        (op, vs, true)
    } else if let Some((op, vs)) = check_lr(r, l) {
        (op, vs, false)
    } else {
        return None;
    };
    let mut g_sym: Option<SymId> = None;
    let mut order = [0usize; 3];
    let mut neg_k = 0usize;
    let mut seen = [false; 3];
    for (i, lit) in cl.lits.iter().enumerate() {
        if i == pos_idx {
            continue;
        }
        let FoAtom::Pred(p, args) = &lit.atom else {
            return None;
        };
        if args.len() != 1 {
            return None;
        }
        let FoTerm::Var(v) = args[0] else {
            return None;
        };
        if let Some(gs) = g_sym {
            if gs != *p {
                return None;
            }
        } else {
            g_sym = Some(*p);
        }
        let slot = vars.iter().position(|&vv| vv == v)?;
        if seen[slot] {
            return None;
        }
        seen[slot] = true;
        order[neg_k] = slot;
        neg_k += 1;
    }
    Some((op, g_sym?, order, lhs_is_right))
}

/// Match a carrier-indexed associativity clause:
/// `~H(S) | ~in(X, car(S)) | ~in(Y, car(S)) | ~in(Z, car(S)) | app(op(S), pair(X, app(op(S), pair(Y, Z)))) = ...`
struct CarrierAssocPattern {
    cid: ClauseId,
    struct_guard_pred: SymId,
    struct_var: VarId,
    mem_pred: SymId,
    carrier_pat: FoTerm,
    app_sym: SymId,
    op_pat: FoTerm,
    pair_sym: SymId,
    lhs_is_right: bool,
}

fn match_carrier_assoc(
    cid: ClauseId,
    cl: &super::calculus::FoClause,
) -> Option<CarrierAssocPattern> {
    if cl.lits.len() != 5 {
        return None;
    }
    let pos_idx = cl.lits.iter().position(|l| l.positive)?;
    if cl.lits.iter().filter(|l| l.positive).count() != 1 {
        return None;
    }
    let FoAtom::Eq(l, r) = &cl.lits[pos_idx].atom else {
        return None;
    };
    let check_lr = |rn: &FoTerm, ln: &FoTerm| -> Option<(SymId, FoTerm, SymId, [VarId; 3])> {
        let FoTerm::App(app, ra) = rn else {
            return None;
        };
        let FoTerm::App(app2, la) = ln else {
            return None;
        };
        if app != app2 || ra.len() != 2 || la.len() != 2 || ra[0] != la[0] {
            return None;
        }
        let op_pat = ra[0].clone();
        let FoTerm::App(pair, rp) = &ra[1] else {
            return None;
        };
        let FoTerm::App(pair2, lp) = &la[1] else {
            return None;
        };
        if pair != pair2 || rp.len() != 2 || lp.len() != 2 {
            return None;
        }
        let FoTerm::Var(x) = rp[0] else { return None };
        let FoTerm::App(app3, r_in) = &rp[1] else {
            return None;
        };
        if app3 != app || r_in.len() != 2 || r_in[0] != op_pat {
            return None;
        }
        let FoTerm::App(pair3, r_inp) = &r_in[1] else {
            return None;
        };
        if pair3 != pair || r_inp.len() != 2 {
            return None;
        }
        let (FoTerm::Var(y), FoTerm::Var(z)) = (&r_inp[0], &r_inp[1]) else {
            return None;
        };
        let FoTerm::App(app4, l_in) = &lp[0] else {
            return None;
        };
        if app4 != app || l_in.len() != 2 || l_in[0] != op_pat {
            return None;
        }
        let FoTerm::App(pair4, l_inp) = &l_in[1] else {
            return None;
        };
        if pair4 != pair || l_inp.len() != 2 {
            return None;
        }
        if l_inp[0] != FoTerm::Var(x)
            || l_inp[1] != FoTerm::Var(*y)
            || lp[1] != FoTerm::Var(*z)
            || x == *y
            || x == *z
            || y == z
        {
            return None;
        }
        Some((*app, op_pat, *pair, [x, *y, *z]))
    };
    let (app_sym, op_pat, pair_sym, xyz, lhs_is_right) = if let Some((a, o, p, vs)) = check_lr(l, r)
    {
        (a, o, p, vs, true)
    } else if let Some((a, o, p, vs)) = check_lr(r, l) {
        (a, o, p, vs, false)
    } else {
        return None;
    };
    let mut struct_guard: Option<(SymId, VarId)> = None;
    let mut mem_pred: Option<SymId> = None;
    let mut carrier_pat: Option<FoTerm> = None;
    let mut seen = [false; 3];
    for (i, lit) in cl.lits.iter().enumerate() {
        if i == pos_idx {
            continue;
        }
        let FoAtom::Pred(p, args) = &lit.atom else {
            return None;
        };
        if args.len() == 1 {
            let FoTerm::Var(sv) = args[0] else {
                return None;
            };
            if xyz.contains(&sv) || struct_guard.is_some() {
                return None;
            }
            struct_guard = Some((*p, sv));
        } else if args.len() == 2 {
            let FoTerm::Var(v) = args[0] else {
                return None;
            };
            let slot = xyz.iter().position(|&vv| vv == v)?;
            if seen[slot] {
                return None;
            }
            seen[slot] = true;
            if let Some(mp) = mem_pred {
                if mp != *p {
                    return None;
                }
            } else {
                mem_pred = Some(*p);
            }
            if let Some(cp) = &carrier_pat {
                if *cp != args[1] {
                    return None;
                }
            } else {
                carrier_pat = Some(args[1].clone());
            }
        } else {
            return None;
        }
    }
    let (struct_guard_pred, struct_var) = struct_guard?;
    if !seen.iter().all(|&s| s) {
        return None;
    }
    Some(CarrierAssocPattern {
        cid,
        struct_guard_pred,
        struct_var,
        mem_pred: mem_pred?,
        carrier_pat: carrier_pat?,
        app_sym,
        op_pat,
        pair_sym,
        lhs_is_right,
    })
}

/// Replace subterm at `path` inside `term` with `replacement`.
fn replace_at_path(term: &FoTerm, path: &[usize], replacement: FoTerm) -> FoTerm {
    if path.is_empty() {
        return replacement;
    }
    match term {
        FoTerm::App(sym, args) => {
            let idx = path[0];
            if idx < args.len() {
                let updated = replace_at_path(&args[idx], &path[1..], replacement);
                FoTerm::App(*sym, args.with_replaced(idx, updated))
            } else {
                term.clone()
            }
        }
        FoTerm::Var(_) => term.clone(),
    }
}

/// Extract subterm at `path` inside `term`.
fn subterm_at_path<'a>(term: &'a FoTerm, path: &[usize]) -> Option<&'a FoTerm> {
    let mut cur = term;
    for &idx in path {
        match cur {
            FoTerm::App(_, args) if idx < args.len() => cur = &args[idx],
            _ => return None,
        }
    }
    Some(cur)
}

/// Apply a ground unit equality `eq_cid` (`l = r`) to `target_cid` at `(target_lit, arg_index, path)`
/// using `StepOrigin::Demodulation`. Verifies the target subterm exactly matches `from`!
fn demod_ground_step(
    target_cid: ClauseId,
    target_lit: usize,
    arg_index: usize,
    path: &[usize],
    eq_cid: ClauseId,
    lhs_to_rhs: bool,
    arena: &mut ClauseArena,
) -> Option<ClauseId> {
    let (from, to) = {
        let eq_cl = arena.get(eq_cid);
        if eq_cl.lits.len() != 1 || !eq_cl.lits[0].positive {
            return None;
        }
        let FoAtom::Eq(l, r) = &eq_cl.lits[0].atom else {
            return None;
        };
        if !l.is_ground() || !r.is_ground() {
            return None;
        }
        if lhs_to_rhs {
            (l.clone(), r.clone())
        } else {
            (r.clone(), l.clone())
        }
    };
    let new_lits = {
        let tcl = arena.get(target_cid);
        if target_lit >= tcl.lits.len() {
            return None;
        }
        let mut lits = tcl.lits.clone();
        match &mut lits[target_lit].atom {
            FoAtom::Eq(l, r) => {
                let side = if arg_index == 0 {
                    l
                } else if arg_index == 1 {
                    r
                } else {
                    return None;
                };
                if subterm_at_path(side, path)? != &from {
                    return None;
                }
                *side = replace_at_path(side, path, to);
            }
            FoAtom::Pred(_, args) => {
                let arg = args.get(arg_index)?;
                if subterm_at_path(arg, path)? != &from {
                    return None;
                }
                let updated = replace_at_path(arg, path, to);
                *args = args.with_replaced(arg_index, updated);
            }
        }
        lits
    };
    let cid = arena.alloc(
        new_lits,
        StepOrigin::Demodulation {
            eq_c: eq_cid,
            lhs_to_rhs,
            target_c: target_cid,
            target_lit,
            arg_index,
            path: path.to_vec(),
            matcher: FoSubst::new(),
        },
        0,
        0,
    );
    Some(cid)
}

/// Resolve a guarded unary/binary/ternary rule against exact ground guard proof units (matching
/// each negative guard position in order via `resolve_horn_with_ground_units`).
fn instantiate_guarded_eq(
    rule_cid: ClauseId,
    guard_cids: &[ClauseId],
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
) -> Option<ClauseId> {
    let res = resolve_horn_with_ground_units(rule_cid, guard_cids, sym_sorts, arena)?;
    let cl = arena.get(res);
    if cl.lits.len() == 1
        && cl.lits[0].positive
        && matches!(&cl.lits[0].atom, FoAtom::Eq(l, r) if l.is_ground() && r.is_ground())
    {
        Some(res)
    } else {
        None
    }
}

/// Guard proof oracle with memoization, closure rules, and ground-equality transfer.
struct GuardOracle<'a> {
    guard: GuardShape,
    op: BinOpShape,
    closure_cid: Option<(ClauseId, [usize; 2])>,
    neg_sym: Option<SymId>,
    neg_closure_cid: Option<ClauseId>,
    extra_unary_closures: Vec<(SymId, ClauseId)>,
    extra_binary_closures: Vec<(SymId, ClauseId, [usize; 2])>,
    proofs: HashMap<FoTerm, ClauseId>,
    sym_sorts: &'a [u16],
    arena: &'a mut ClauseArena,
}

impl<'a> GuardOracle<'a> {
    fn ensure(&mut self, t: &FoTerm, depth: usize) -> Option<ClauseId> {
        if let Some(&cid) = self.proofs.get(t) {
            return Some(cid);
        }
        if depth > 24 || !t.is_ground() {
            return None;
        }
        // Binary `op` closure: `~G(X) | ~G(Y) | G(op(X, Y))`.
        if let Some((a, b)) = self.op.match_op(t) {
            if let Some((cl_cid, order)) = self.closure_cid {
                let ga = self.ensure(a, depth + 1)?;
                let gb = self.ensure(b, depth + 1)?;
                let pair = [ga, gb];
                let ordered = [pair[order[0]], pair[order[1]]];
                let res =
                    resolve_horn_with_ground_units(cl_cid, &ordered, self.sym_sorts, self.arena)?;
                self.proofs.insert(t.clone(), res);
                return Some(res);
            }
        }
        // Unary `neg` closure: `~G(X) | G(neg(X))`.
        if let (Some(ns), Some(nc_cid)) = (self.neg_sym, self.neg_closure_cid) {
            if let FoTerm::App(s, args) = t {
                if *s == ns && args.len() == 1 {
                    let ga = self.ensure(&args[0], depth + 1)?;
                    let res =
                        resolve_horn_with_ground_units(nc_cid, &[ga], self.sym_sorts, self.arena)?;
                    self.proofs.insert(t.clone(), res);
                    return Some(res);
                }
            }
        }
        // Extra unary/binary closure axioms (e.g. `G(X) & G(Y) => G(mul(X, Y))`).
        if let FoTerm::App(s, args) = t {
            if args.len() == 1 {
                for i in 0..self.extra_unary_closures.len() {
                    let (fs, rcid) = self.extra_unary_closures[i];
                    if fs == *s {
                        if let Some(ga) = self.ensure(&args[0], depth + 1) {
                            if let Some(res) = resolve_horn_with_ground_units(
                                rcid,
                                &[ga],
                                self.sym_sorts,
                                self.arena,
                            ) {
                                self.proofs.insert(t.clone(), res);
                                return Some(res);
                            }
                        }
                    }
                }
            } else if args.len() == 2 {
                for i in 0..self.extra_binary_closures.len() {
                    let (fs, rcid, order) = self.extra_binary_closures[i];
                    if fs == *s {
                        if let (Some(ga), Some(gb)) = (
                            self.ensure(&args[0], depth + 1),
                            self.ensure(&args[1], depth + 1),
                        ) {
                            let pair = [ga, gb];
                            let ordered = [pair[order[0]], pair[order[1]]];
                            if let Some(res) = resolve_horn_with_ground_units(
                                rcid,
                                &ordered,
                                self.sym_sorts,
                                self.arena,
                            ) {
                                self.proofs.insert(t.clone(), res);
                                return Some(res);
                            }
                        }
                    }
                }
            }
        }
        let _ = &self.guard;
        None
    }
}

type ExtraUnaryClosures = Vec<(SymId, ClauseId)>;
type ExtraBinaryClosures = Vec<(SymId, ClauseId, [usize; 2])>;

/// Extract companion axioms for a direct guarded binary op `(op_sym, guard_sym)`.
fn build_direct_algebra(
    op_sym: SymId,
    guard_sym: SymId,
    assoc_cid: ClauseId,
    assoc_guard_order: [usize; 3],
    assoc_lhs_is_right: bool,
    input_cids: &[ClauseId],
    arena: &ClauseArena,
) -> (GuardedAlgebra, ExtraUnaryClosures, ExtraBinaryClosures) {
    let mut closure_cid = None;
    let mut comm_cid = None;
    let mut id_term: Option<FoTerm> = None;
    let mut left_id_cid = None;
    let mut right_id_cid = None;
    let mut neg_sym: Option<SymId> = None;
    let mut neg_closure_cid = None;
    let mut left_inv_cid = None;
    let mut right_inv_cid = None;
    let mut neg_dist_cid = None;
    let mut extra_unary_closures = Vec::new();
    let mut extra_binary_closures = Vec::new();
    let mut ground_inv_pairs = Vec::new();

    for &cid in input_cids {
        let cl = arena.get(cid);
        let pos_cnt = cl.lits.iter().filter(|l| l.positive).count();
        if pos_cnt != 1 {
            continue;
        }
        let pos_idx = cl.lits.iter().position(|l| l.positive).unwrap();
        // Check all negative literals are unary `~G(Var)`.
        let mut neg_vars: Vec<VarId> = Vec::new();
        let mut all_g = true;
        for (i, lit) in cl.lits.iter().enumerate() {
            if i == pos_idx {
                continue;
            }
            if let FoAtom::Pred(p, args) = &lit.atom {
                if *p == guard_sym && args.len() == 1 {
                    if let FoTerm::Var(v) = args[0] {
                        neg_vars.push(v);
                        continue;
                    }
                }
            }
            all_g = false;
            break;
        }
        if !all_g || neg_vars.is_empty() {
            continue;
        }
        match &cl.lits[pos_idx].atom {
            FoAtom::Pred(hp, hargs) if *hp == guard_sym && hargs.len() == 1 => {
                if let FoTerm::App(fs, fargs) = &hargs[0] {
                    if neg_vars.len() == 2 && fargs.len() == 2 {
                        if let (FoTerm::Var(v0), FoTerm::Var(v1)) = (&fargs[0], &fargs[1]) {
                            if v0 != v1 {
                                let order = if neg_vars[0] == *v0 && neg_vars[1] == *v1 {
                                    Some([0, 1])
                                } else if neg_vars[0] == *v1 && neg_vars[1] == *v0 {
                                    Some([1, 0])
                                } else {
                                    None
                                };
                                if let Some(ord) = order {
                                    if *fs == op_sym {
                                        closure_cid = Some((cid, ord));
                                    } else {
                                        extra_binary_closures.push((*fs, cid, ord));
                                    }
                                }
                            }
                        }
                    } else if neg_vars.len() == 1
                        && fargs.len() == 1
                        && fargs[0] == FoTerm::Var(neg_vars[0])
                    {
                        extra_unary_closures.push((*fs, cid));
                    }
                }
            }
            FoAtom::Eq(l, r) => {
                if neg_vars.len() == 2 && neg_vars[0] != neg_vars[1] {
                    let (v0, v1) = (neg_vars[0], neg_vars[1]);
                    // Commutativity: `op(X, Y) = op(Y, X)`
                    if let (FoTerm::App(s1, a1), FoTerm::App(s2, a2)) = (l, r) {
                        if *s1 == op_sym
                            && *s2 == op_sym
                            && a1.len() == 2
                            && a2.len() == 2
                            && a1[0] == a2[1]
                            && a1[1] == a2[0]
                            && a1[0] != a1[1]
                        {
                            if let (FoTerm::Var(x), FoTerm::Var(y)) = (&a1[0], &a1[1]) {
                                if (*x == v0 && *y == v1) || (*x == v1 && *y == v0) {
                                    let ord = if v0 == *x { [0, 1] } else { [1, 0] };
                                    comm_cid = Some((cid, ord));
                                }
                            }
                        }
                    }
                    // Inverse distributivity: `neg(op(X, Y)) = op(neg(X), neg(Y))` (or anti-hom).
                    for (lhs, rhs, lhs_is_neg_op) in [(l, r, true), (r, l, false)] {
                        if let (FoTerm::App(ns, na), FoTerm::App(os, oa)) = (lhs, rhs) {
                            if na.len() == 1 && *os == op_sym && oa.len() == 2 {
                                if let FoTerm::App(os2, ia) = &na[0] {
                                    if *os2 == op_sym && ia.len() == 2 {
                                        if let (
                                            FoTerm::Var(x),
                                            FoTerm::Var(y),
                                            FoTerm::App(ns1, a1),
                                            FoTerm::App(ns2, a2),
                                        ) = (&ia[0], &ia[1], &oa[0], &oa[1])
                                        {
                                            if ns1 == ns
                                                && ns2 == ns
                                                && a1.len() == 1
                                                && a2.len() == 1
                                                && x != y
                                                && ((*x == v0 && *y == v1)
                                                    || (*x == v1 && *y == v0))
                                            {
                                                let ord = if v0 == *x { [0, 1] } else { [1, 0] };
                                                if a1[0] == FoTerm::Var(*x)
                                                    && a2[0] == FoTerm::Var(*y)
                                                {
                                                    neg_sym = Some(*ns);
                                                    neg_dist_cid =
                                                        Some((cid, ord, lhs_is_neg_op, false));
                                                } else if a1[0] == FoTerm::Var(*y)
                                                    && a2[0] == FoTerm::Var(*x)
                                                {
                                                    neg_sym = Some(*ns);
                                                    neg_dist_cid =
                                                        Some((cid, ord, lhs_is_neg_op, true));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if neg_vars.len() == 1 {
                    let v = neg_vars[0];
                    for (lhs, rhs, lhs_is_op) in [(l, r, true), (r, l, false)] {
                        let FoTerm::App(os, oa) = lhs else {
                            continue;
                        };
                        if *os != op_sym || oa.len() != 2 {
                            continue;
                        }
                        // Identity: `op(e, X) = X` or `op(X, e) = X`
                        if *rhs == FoTerm::Var(v) {
                            if oa[1] == FoTerm::Var(v) && oa[0].is_ground() {
                                id_term = Some(oa[0].clone());
                                left_id_cid = Some((cid, lhs_is_op));
                            } else if oa[0] == FoTerm::Var(v) && oa[1].is_ground() {
                                id_term = Some(oa[1].clone());
                                right_id_cid = Some((cid, lhs_is_op));
                            }
                        }
                        // Inverse: `op(X, neg(X)) = e` or `op(neg(X), X) = e`
                        if rhs.is_ground() {
                            if oa[0] == FoTerm::Var(v) {
                                if let FoTerm::App(ns, na) = &oa[1] {
                                    if na.len() == 1 && na[0] == FoTerm::Var(v) {
                                        neg_sym = Some(*ns);
                                        if id_term.is_none() || id_term.as_ref() == Some(rhs) {
                                            id_term = Some(rhs.clone());
                                            right_inv_cid = Some((cid, lhs_is_op));
                                        }
                                    }
                                }
                            } else if oa[1] == FoTerm::Var(v) {
                                if let FoTerm::App(ns, na) = &oa[0] {
                                    if na.len() == 1 && na[0] == FoTerm::Var(v) {
                                        neg_sym = Some(*ns);
                                        if id_term.is_none() || id_term.as_ref() == Some(rhs) {
                                            id_term = Some(rhs.clone());
                                            left_inv_cid = Some((cid, lhs_is_op));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if let Some(ns) = neg_sym {
        for &(fs, rcid) in &extra_unary_closures {
            if fs == ns {
                neg_closure_cid = Some(rcid);
                break;
            }
        }
    }
    if let Some(id_t) = &id_term {
        for &cid in input_cids {
            let cl = arena.get(cid);
            if cl.lits.len() == 1 && cl.lits[0].positive {
                if let FoAtom::Eq(l, r) = &cl.lits[0].atom {
                    if l.is_ground() && r.is_ground() {
                        if r == id_t {
                            if let FoTerm::App(os, oa) = l {
                                if *os == op_sym && oa.len() == 2 {
                                    ground_inv_pairs.push((
                                        oa[0].clone(),
                                        oa[1].clone(),
                                        cid,
                                        true,
                                    ));
                                }
                            }
                        } else if l == id_t {
                            if let FoTerm::App(os, oa) = r {
                                if *os == op_sym && oa.len() == 2 {
                                    ground_inv_pairs.push((
                                        oa[0].clone(),
                                        oa[1].clone(),
                                        cid,
                                        false,
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    (
        GuardedAlgebra {
            op: BinOpShape::Direct { op: op_sym },
            guard: GuardShape::Unary(guard_sym),
            assoc_cid,
            assoc_guard_order,
            assoc_lhs_is_right,
            closure_cid,
            comm_cid,
            id_term,
            left_id_cid,
            right_id_cid,
            neg_sym,
            neg_closure_cid,
            left_inv_cid,
            right_inv_cid,
            neg_dist_cid,
            ground_inv_pairs,
        },
        extra_unary_closures,
        extra_binary_closures,
    )
}

/// Detect and instantiate carrier-indexed guarded associative algebras (e.g. groups `app(op(G), opair(x, y))`).
fn build_carrier_algebras(
    input_cids: &[ClauseId],
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
) -> Vec<GuardedAlgebra> {
    let mut patterns: Vec<CarrierAssocPattern> = Vec::new();
    for &cid in input_cids {
        if let Some(pat) = match_carrier_assoc(cid, arena.get(cid)) {
            patterns.push(pat);
        }
    }
    if patterns.is_empty() {
        return Vec::new();
    }

    // 2-round unary predicate hierarchy closure (`is_group(G) => is_monoid(G) => is_unital(G)`).
    let mut unary_units: BTreeMap<(SymId, FoTerm), ClauseId> = BTreeMap::new();
    let mut unary_rules: Vec<(SymId, SymId, ClauseId)> = Vec::new();
    for &cid in input_cids {
        let cl = arena.get(cid);
        if cl.lits.len() == 1 && cl.lits[0].positive {
            if let FoAtom::Pred(p, args) = &cl.lits[0].atom {
                if args.len() == 1 && args[0].is_ground() {
                    unary_units.insert((*p, args[0].clone()), cid);
                }
            }
        } else if cl.lits.len() == 2 {
            let (neg_l, pos_l) = match (cl.lits[0].positive, cl.lits[1].positive) {
                (false, true) => (&cl.lits[0], &cl.lits[1]),
                (true, false) => (&cl.lits[1], &cl.lits[0]),
                _ => continue,
            };
            if let (FoAtom::Pred(np, na), FoAtom::Pred(pp, pa)) = (&neg_l.atom, &pos_l.atom) {
                if na.len() == 1
                    && pa.len() == 1
                    && na[0] == pa[0]
                    && matches!(na[0], FoTerm::Var(_))
                {
                    unary_rules.push((*np, *pp, cid));
                }
            }
        }
    }
    for _ in 0..3 {
        let mut added = Vec::new();
        for &(np, pp, rcid) in &unary_rules {
            for ((up, term), &ucid) in &unary_units {
                if *up == np && !unary_units.contains_key(&(pp, term.clone())) {
                    if let Some(res) =
                        resolve_horn_with_ground_units(rcid, &[ucid], sym_sorts, arena)
                    {
                        added.push(((pp, term.clone()), res));
                    }
                }
            }
        }
        if added.is_empty() {
            break;
        }
        for (k, v) in added {
            unary_units.insert(k, v);
        }
    }

    let mut out = Vec::new();
    for pat in patterns {
        let matching_structs: Vec<(FoTerm, ClauseId)> = unary_units
            .iter()
            .filter(|((p, _), _)| *p == pat.struct_guard_pred)
            .map(|((_, t), &cid)| (t.clone(), cid))
            .collect();
        for (s_term, s_cid) in matching_structs {
            let mut subst = FoSubst::new();
            subst.bindings.push((pat.struct_var, s_term.clone()));
            let op_term = subst.apply_term(&pat.op_pat);
            let carrier = subst.apply_term(&pat.carrier_pat);
            if !op_term.is_ground() || !carrier.is_ground() {
                continue;
            }
            // Discharge `~H(S_0)` from `pat.cid` via 1 `Resolution` step!
            let neg_s_idx = arena
                .get(pat.cid)
                .lits
                .iter()
                .position(|l| !l.positive && matches!(&l.atom, FoAtom::Pred(p, a) if *p == pat.struct_guard_pred && a.len() == 1));
            let Some(ns_idx) = neg_s_idx else {
                continue;
            };
            let max_v = arena.get(pat.cid).max_var();
            let mut tmp = Vec::new();
            if !binary_resolve_inferences(
                pat.cid,
                &[ns_idx],
                max_v,
                s_cid,
                &[0],
                sym_sorts,
                arena,
                0,
                &mut tmp,
            ) || tmp.is_empty()
            {
                continue;
            }
            let inst_assoc_cid = tmp[0];
            // Compute `assoc_guard_order` for `inst_assoc_cid`.
            let inst_cl = arena.get(inst_assoc_cid);
            let Some(pos_i) = inst_cl.lits.iter().position(|l| l.positive) else {
                continue;
            };
            let FoAtom::Eq(el, er) = &inst_cl.lits[pos_i].atom else {
                continue;
            };
            let op_shape = BinOpShape::Carrier {
                app: pat.app_sym,
                op_term: op_term.clone(),
                pair: pat.pair_sym,
            };
            let rn = if pat.lhs_is_right { el } else { er };
            let Some((x_t, yz_t)) = op_shape.match_op(rn) else {
                continue;
            };
            let Some((y_t, z_t)) = op_shape.match_op(yz_t) else {
                continue;
            };
            let (FoTerm::Var(vx), FoTerm::Var(vy), FoTerm::Var(vz)) = (x_t, y_t, z_t) else {
                continue;
            };
            let xyz = [*vx, *vy, *vz];
            let mut order = [0usize; 3];
            let mut nk = 0usize;
            let mut ok = true;
            for (i, lit) in inst_cl.lits.iter().enumerate() {
                if i == pos_i {
                    continue;
                }
                if let FoAtom::Pred(p, a) = &lit.atom {
                    if *p == pat.mem_pred && a.len() == 2 && a[1] == carrier {
                        if let FoTerm::Var(v) = a[0] {
                            if let Some(slot) = xyz.iter().position(|&vv| vv == v) {
                                order[nk] = slot;
                                nk += 1;
                                continue;
                            }
                        }
                    }
                }
                ok = false;
                break;
            }
            if !ok || nk != 3 {
                continue;
            }

            // Look for left/right identity axioms `~U(S) | ~in(X, car(S)) | M(e(S), X) = X`.
            let mut id_term = None;
            let mut left_id_cid = None;
            let mut right_id_cid = None;
            for &cid in input_cids {
                let cl = arena.get(cid);
                if cl.lits.len() != 3 || cl.lits.iter().filter(|l| l.positive).count() != 1 {
                    continue;
                }
                let pi = cl.lits.iter().position(|l| l.positive).unwrap();
                let FoAtom::Eq(il, ir) = &cl.lits[pi].atom else {
                    continue;
                };
                // Find structure guard `~U(S)` and membership guard `~in(X, car(S))`.
                let mut sg: Option<(usize, SymId, VarId)> = None;
                let mut mg: Option<(VarId, FoTerm)> = None;
                for (i, lit) in cl.lits.iter().enumerate() {
                    if i == pi {
                        continue;
                    }
                    if let FoAtom::Pred(p, a) = &lit.atom {
                        if a.len() == 1 {
                            if let FoTerm::Var(sv) = a[0] {
                                sg = Some((i, *p, sv));
                            }
                        } else if a.len() == 2 && *p == pat.mem_pred {
                            if let FoTerm::Var(xv) = a[0] {
                                mg = Some((xv, a[1].clone()));
                            }
                        }
                    }
                }
                let (Some((sg_idx, sg_pred, sg_var)), Some((xv, car_p))) = (sg, mg) else {
                    continue;
                };
                let Some(&u_cid) = unary_units.get(&(sg_pred, s_term.clone())) else {
                    continue;
                };
                let mut st = FoSubst::new();
                st.bindings.push((sg_var, s_term.clone()));
                if st.apply_term(&car_p) != carrier {
                    continue;
                }
                let il_s = st.apply_term(il);
                let ir_s = st.apply_term(ir);
                for (lhs, rhs, lhs_is_op) in [(&il_s, &ir_s, true), (&ir_s, &il_s, false)] {
                    if *rhs != FoTerm::Var(xv) {
                        continue;
                    }
                    let Some((a0, a1)) = op_shape.match_op(lhs) else {
                        continue;
                    };
                    let is_left = *a1 == FoTerm::Var(xv) && a0.is_ground();
                    let is_right = *a0 == FoTerm::Var(xv) && a1.is_ground();
                    if !is_left && !is_right {
                        continue;
                    }
                    let mv = arena.get(cid).max_var();
                    let mut rt = Vec::new();
                    if binary_resolve_inferences(
                        cid,
                        &[sg_idx],
                        mv,
                        u_cid,
                        &[0],
                        sym_sorts,
                        arena,
                        0,
                        &mut rt,
                    )
                        && !rt.is_empty()
                    {
                        if is_left {
                            id_term = Some(a0.clone());
                            left_id_cid = Some((rt[0], lhs_is_op));
                        } else {
                            id_term = Some(a1.clone());
                            right_id_cid = Some((rt[0], lhs_is_op));
                        }
                    }
                }
            }

            // Look for carrier-indexed binary closure:
            // `~U(S) | ~in(X, car(S)) | ~in(Y, car(S)) | in(M(X, Y), car(S))`
            let mut closure_cid = None;
            for &cid in input_cids {
                let cl = arena.get(cid);
                if cl.lits.len() != 4 || cl.lits.iter().filter(|l| l.positive).count() != 1 {
                    continue;
                }
                let pi = cl.lits.iter().position(|l| l.positive).unwrap();
                let FoAtom::Pred(pp, pa) = &cl.lits[pi].atom else {
                    continue;
                };
                if *pp != pat.mem_pred || pa.len() != 2 {
                    continue;
                }
                let mut sg: Option<(usize, SymId, VarId)> = None;
                let mut mem_guards: Vec<(VarId, FoTerm)> = Vec::new();
                for (i, lit) in cl.lits.iter().enumerate() {
                    if i == pi {
                        continue;
                    }
                    if let FoAtom::Pred(p, a) = &lit.atom {
                        if a.len() == 1 {
                            if let FoTerm::Var(sv) = a[0] {
                                sg = Some((i, *p, sv));
                            }
                        } else if a.len() == 2 && *p == pat.mem_pred {
                            if let FoTerm::Var(xv) = a[0] {
                                mem_guards.push((xv, a[1].clone()));
                            }
                        }
                    }
                }
                let Some((sg_idx, sg_pred, sg_var)) = sg else {
                    continue;
                };
                if mem_guards.len() != 2 || mem_guards[0].0 == mem_guards[1].0 {
                    continue;
                }
                let Some(&u_cid) = unary_units.get(&(sg_pred, s_term.clone())) else {
                    continue;
                };
                let mut st = FoSubst::new();
                st.bindings.push((sg_var, s_term.clone()));
                if st.apply_term(&pa[1]) != carrier
                    || st.apply_term(&mem_guards[0].1) != carrier
                    || st.apply_term(&mem_guards[1].1) != carrier
                {
                    continue;
                }
                let head_op = st.apply_term(&pa[0]);
                let Some((op_l, op_r)) = op_shape.match_op(&head_op) else {
                    continue;
                };
                let (FoTerm::Var(vx), FoTerm::Var(vy)) = (op_l, op_r) else {
                    continue;
                };
                let order = if mem_guards[0].0 == *vx && mem_guards[1].0 == *vy {
                    [0, 1]
                } else if mem_guards[0].0 == *vy && mem_guards[1].0 == *vx {
                    [1, 0]
                } else {
                    continue;
                };
                let mv = arena.get(cid).max_var();
                let mut rt = Vec::new();
                if binary_resolve_inferences(
                    cid,
                    &[sg_idx],
                    mv,
                    u_cid,
                    &[0],
                    sym_sorts,
                    arena,
                    0,
                    &mut rt,
                )
                    && !rt.is_empty()
                {
                    closure_cid = Some((rt[0], order));
                    break;
                }
            }

            // Collect ground inverse pairs `M(a, b) = e`, including those instantiated from
            // carrier-indexed inverse axioms `~U(S) | ~in(X, car(S)) | M(inv(S, X), X) = id(S)`!
            let mut ground_inv_pairs = Vec::new();
            if let Some(id_t) = &id_term {
                for &cid in input_cids {
                    let cl = arena.get(cid);
                    if cl.lits.len() == 1 && cl.lits[0].positive {
                        if let FoAtom::Eq(l, r) = &cl.lits[0].atom {
                            if l.is_ground() && r.is_ground() {
                                if r == id_t {
                                    if let Some((a, b)) = op_shape.match_op(l) {
                                        ground_inv_pairs.push((a.clone(), b.clone(), cid, true));
                                    }
                                } else if l == id_t {
                                    if let Some((a, b)) = op_shape.match_op(r) {
                                        ground_inv_pairs.push((a.clone(), b.clone(), cid, false));
                                    }
                                }
                            }
                        }
                    }
                }
                // Instantiate carrier-indexed inverse axioms on every known ground `in(g, carrier)` unit!
                let mut ground_members: Vec<ClauseId> = Vec::new();
                for &cid in input_cids {
                    let cl = arena.get(cid);
                    if cl.lits.len() == 1 && cl.lits[0].positive {
                        if let FoAtom::Pred(p, a) = &cl.lits[0].atom {
                            if *p == pat.mem_pred
                                && a.len() == 2
                                && a[0].is_ground()
                                && a[1] == carrier
                            {
                                ground_members.push(cid);
                            }
                        }
                    }
                }
                if !ground_members.is_empty() {
                    for &cid in input_cids {
                        let cl = arena.get(cid);
                        if cl.lits.len() != 3 || cl.lits.iter().filter(|l| l.positive).count() != 1
                        {
                            continue;
                        }
                        let pi = cl.lits.iter().position(|l| l.positive).unwrap();
                        let FoAtom::Eq(il, ir) = &cl.lits[pi].atom else {
                            continue;
                        };
                        let mut sg: Option<(usize, SymId, VarId)> = None;
                        let mut mg: Option<(VarId, FoTerm)> = None;
                        for (i, lit) in cl.lits.iter().enumerate() {
                            if i == pi {
                                continue;
                            }
                            if let FoAtom::Pred(p, a) = &lit.atom {
                                if a.len() == 1 {
                                    if let FoTerm::Var(sv) = a[0] {
                                        sg = Some((i, *p, sv));
                                    }
                                } else if a.len() == 2 && *p == pat.mem_pred {
                                    if let FoTerm::Var(xv) = a[0] {
                                        mg = Some((xv, a[1].clone()));
                                    }
                                }
                            }
                        }
                        let (Some((sg_idx, sg_pred, sg_var)), Some((_xv, car_p))) = (sg, mg) else {
                            continue;
                        };
                        let Some(&u_cid) = unary_units.get(&(sg_pred, s_term.clone())) else {
                            continue;
                        };
                        let mut st = FoSubst::new();
                        st.bindings.push((sg_var, s_term.clone()));
                        if st.apply_term(&car_p) != carrier {
                            continue;
                        }
                        let il_s = st.apply_term(il);
                        let ir_s = st.apply_term(ir);
                        let is_inv_eq = (&ir_s == id_t && op_shape.match_op(&il_s).is_some())
                            || (&il_s == id_t && op_shape.match_op(&ir_s).is_some());
                        if !is_inv_eq {
                            continue;
                        }
                        let mv = arena.get(cid).max_var();
                        let mut rt = Vec::new();
                        if binary_resolve_inferences(
                            cid,
                            &[sg_idx],
                            mv,
                            u_cid,
                            &[0],
                            sym_sorts,
                            arena,
                            0,
                            &mut rt,
                        ) && !rt.is_empty()
                        {
                            let inst_inv = rt[0];
                            for &mcid in &ground_members {
                                if ground_inv_pairs.len() >= 16 {
                                    break;
                                }
                                if let Some(eq_cid) =
                                    instantiate_guarded_eq(inst_inv, &[mcid], sym_sorts, arena)
                                {
                                    let ecl = arena.get(eq_cid);
                                    if let FoAtom::Eq(el, er) = &ecl.lits[0].atom {
                                        if er == id_t {
                                            if let Some((a, b)) = op_shape.match_op(el) {
                                                ground_inv_pairs.push((
                                                    a.clone(),
                                                    b.clone(),
                                                    eq_cid,
                                                    true,
                                                ));
                                            }
                                        } else if el == id_t {
                                            if let Some((a, b)) = op_shape.match_op(er) {
                                                ground_inv_pairs.push((
                                                    a.clone(),
                                                    b.clone(),
                                                    eq_cid,
                                                    false,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            out.push(GuardedAlgebra {
                op: op_shape,
                guard: GuardShape::Binary {
                    pred: pat.mem_pred,
                    carrier,
                },
                assoc_cid: inst_assoc_cid,
                assoc_guard_order: order,
                assoc_lhs_is_right: pat.lhs_is_right,
                closure_cid,
                comm_cid: None,
                id_term,
                left_id_cid,
                right_id_cid,
                neg_sym: None,
                neg_closure_cid: None,
                left_inv_cid: None,
                right_inv_cid: None,
                neg_dist_cid: None,
                ground_inv_pairs,
            });
        }
    }
    out
}

/// Match a structure-parameterized associativity clause:
/// `±H_1(S) | ... | ±H_k(S) | ~in(X, car(S)) | ~in(Y, car(S)) | ~in(Z, car(S)) | op(S, X, op(S, Y, Z)) = op(S, op(S, X, Y), Z)`
struct ParamDirectAssocPattern {
    cid: ClauseId,
    /// `(lit_idx, pred, needed_unit_positive)` for each unary structure guard `±H_i(S)`.
    struct_guards: Vec<(usize, SymId, bool)>,
    struct_var: VarId,
    mem_pred: SymId,
    carrier_pat: FoTerm,
    op_sym: SymId,
    lhs_is_right: bool,
}

fn match_param_direct_assoc(
    cid: ClauseId,
    cl: &super::calculus::FoClause,
) -> Option<ParamDirectAssocPattern> {
    if !(5..=10).contains(&cl.lits.len()) {
        return None;
    }
    let eq_idx = cl.lits.iter().position(|l| l.positive && matches!(l.atom, FoAtom::Eq(_, _)))?;
    let FoAtom::Eq(l, r) = &cl.lits[eq_idx].atom else {
        return None;
    };
    let check_lr = |rn: &FoTerm, ln: &FoTerm| -> Option<(SymId, VarId, [VarId; 3])> {
        let (FoTerm::App(op1, ra), FoTerm::App(op2, la)) = (rn, ln) else {
            return None;
        };
        if op1 != op2 || ra.len() != 3 || la.len() != 3 || ra[0] != la[0] {
            return None;
        }
        let FoTerm::Var(sv) = ra[0] else { return None };
        let FoTerm::Var(vx) = ra[1] else { return None };
        let FoTerm::App(op3, r_in) = &ra[2] else {
            return None;
        };
        if op3 != op1 || r_in.len() != 3 || r_in[0] != FoTerm::Var(sv) {
            return None;
        }
        let (FoTerm::Var(vy), FoTerm::Var(vz)) = (&r_in[1], &r_in[2]) else {
            return None;
        };
        let FoTerm::App(op4, l_in) = &la[1] else {
            return None;
        };
        if op4 != op1
            || l_in.len() != 3
            || l_in[0] != FoTerm::Var(sv)
            || l_in[1] != FoTerm::Var(vx)
            || l_in[2] != FoTerm::Var(*vy)
            || la[2] != FoTerm::Var(*vz)
        {
            return None;
        }
        if sv == vx || sv == *vy || sv == *vz || vx == *vy || vx == *vz || vy == vz {
            return None;
        }
        Some((*op1, sv, [vx, *vy, *vz]))
    };
    let (op_sym, struct_var, xyz, lhs_is_right) = if let Some((op, sv, vs)) = check_lr(l, r) {
        (op, sv, vs, true)
    } else if let Some((op, sv, vs)) = check_lr(r, l) {
        (op, sv, vs, false)
    } else {
        return None;
    };
    let mut struct_guards: Vec<(usize, SymId, bool)> = Vec::new();
    let mut mem_pred: Option<SymId> = None;
    let mut carrier_pat: Option<FoTerm> = None;
    let mut seen = [false; 3];
    for (i, lit) in cl.lits.iter().enumerate() {
        if i == eq_idx {
            continue;
        }
        let FoAtom::Pred(p, args) = &lit.atom else {
            return None;
        };
        if args.len() == 1 && args[0] == FoTerm::Var(struct_var) {
            struct_guards.push((i, *p, !lit.positive));
        } else if !lit.positive && args.len() == 2 {
            let FoTerm::Var(v) = args[0] else {
                return None;
            };
            let slot = xyz.iter().position(|&vv| vv == v)?;
            if seen[slot] {
                return None;
            }
            seen[slot] = true;
            if let Some(mp) = mem_pred {
                if mp != *p {
                    return None;
                }
            } else {
                mem_pred = Some(*p);
            }
            if let Some(cp) = &carrier_pat {
                if *cp != args[1] {
                    return None;
                }
            } else {
                carrier_pat = Some(args[1].clone());
            }
        } else {
            return None;
        }
    }
    if struct_guards.is_empty() || !seen.iter().all(|&s| s) {
        return None;
    }
    Some(ParamDirectAssocPattern {
        cid,
        struct_guards,
        struct_var,
        mem_pred: mem_pred?,
        carrier_pat: carrier_pat?,
        op_sym,
        lhs_is_right,
    })
}

/// Detect and instantiate structure-parameterized guarded associative algebras
/// `op(S, X, Y)` guarded by signed unary structure attributes `±H_1(S), ..., ±H_k(S)`
/// plus membership guards `~in(X, carrier(S))` (Mizar40/HOL4/Isabelle groups, rings, fields).
fn build_param_direct_algebras(
    input_cids: &[ClauseId],
    sym_sorts: &[u16],
    max_arena: usize,
    arena: &mut ClauseArena,
) -> Vec<GuardedAlgebra> {
    let mut patterns: Vec<ParamDirectAssocPattern> = Vec::new();
    for &cid in input_cids {
        if let Some(pat) = match_param_direct_assoc(cid, arena.get(cid)) {
            patterns.push(pat);
        }
    }
    if patterns.is_empty() {
        return Vec::new();
    }

    // 8-hop signed unary-guard fixpoint (`±H_1(S) | ... | ±H_k(S) | ±Q(S)`).
    let mut unary_units: BTreeMap<(SymId, bool, FoTerm), ClauseId> = BTreeMap::new();
    let mut ground_structs: BTreeSet<FoTerm> = BTreeSet::new();
    let mut unary_rules: Vec<(ClauseId, Vec<(SymId, bool)>)> = Vec::new();
    for &cid in input_cids {
        let cl = arena.get(cid);
        if cl.lits.len() == 1 {
            if let FoAtom::Pred(p, args) = &cl.lits[0].atom {
                if args.len() == 1 && args[0].is_ground() {
                    ground_structs.insert(args[0].clone());
                    unary_units
                        .entry((*p, cl.lits[0].positive, args[0].clone()))
                        .or_insert(cid);
                }
            }
        } else if (2..=7).contains(&cl.lits.len()) {
            let mut single_var: Option<VarId> = None;
            let mut lits_ok = Vec::with_capacity(cl.lits.len());
            let mut ok = true;
            for lit in &cl.lits {
                if let FoAtom::Pred(p, args) = &lit.atom {
                    if args.len() == 1 {
                        if let FoTerm::Var(v) = args[0] {
                            if single_var.is_none_or(|sv| sv == v) {
                                single_var = Some(v);
                                lits_ok.push((*p, lit.positive));
                                continue;
                            }
                        }
                    }
                }
                ok = false;
                break;
            }
            if ok && single_var.is_some() {
                unary_rules.push((cid, lits_ok));
            }
        }
    }
    let mut derived_unary = 0usize;
    for _round in 0..8 {
        if derived_unary >= 128 || arena.len() >= max_arena {
            break;
        }
        let mut added = Vec::new();
        for (rcid, rlits) in &unary_rules {
            if derived_unary + added.len() >= 128 || arena.len() >= max_arena {
                break;
            }
            for s_term in &ground_structs {
                if derived_unary + added.len() >= 128 || arena.len() >= max_arena {
                    break;
                }
                let mut missing_idx: Option<usize> = None;
                let mut missing_cnt = 0usize;
                for (li, &(p, pos)) in rlits.iter().enumerate() {
                    if !unary_units.contains_key(&(p, !pos, s_term.clone())) {
                        missing_idx = Some(li);
                        missing_cnt += 1;
                        if missing_cnt > 1 {
                            break;
                        }
                    }
                }
                if missing_cnt != 1 {
                    continue;
                }
                let head_li = missing_idx.unwrap();
                let (hp, hpos) = rlits[head_li];
                if unary_units.contains_key(&(hp, hpos, s_term.clone())) {
                    continue;
                }
                let mut lit_units = Vec::with_capacity(rlits.len() - 1);
                for (li, &(p, pos)) in rlits.iter().enumerate() {
                    if li != head_li {
                        if let Some(&ucid) = unary_units.get(&(p, !pos, s_term.clone())) {
                            lit_units.push((li, ucid));
                        }
                    }
                }
                if lit_units.len() + 1 == rlits.len() {
                    if let Some(res) = resolve_clause_with_signed_units_partial(
                        *rcid,
                        &lit_units,
                        max_arena,
                        sym_sorts,
                        arena,
                    ) {
                        if arena.get(res).lits.len() == 1 {
                            added.push(((hp, hpos, s_term.clone()), res));
                        }
                    }
                }
            }
        }
        if added.is_empty() {
            break;
        }
        for (k, v) in added {
            if let std::collections::btree_map::Entry::Vacant(e) = unary_units.entry(k) {
                e.insert(v);
                derived_unary += 1;
            }
        }
    }

    let mut out = Vec::new();
    for pat in patterns {
        for s_term in &ground_structs {
            if arena.len() >= max_arena || out.len() >= 8 {
                break;
            }
            let mut sg_units: Vec<(usize, ClauseId)> = Vec::with_capacity(pat.struct_guards.len());
            let mut all_sg = true;
            for &(li, pred, need_pos) in &pat.struct_guards {
                if let Some(&ucid) = unary_units.get(&(pred, need_pos, s_term.clone())) {
                    sg_units.push((li, ucid));
                } else {
                    all_sg = false;
                    break;
                }
            }
            if !all_sg {
                continue;
            }
            let mut subst = FoSubst::new();
            subst.bindings.push((pat.struct_var, s_term.clone()));
            let carrier = subst.apply_term(&pat.carrier_pat);
            if !carrier.is_ground() {
                continue;
            }
            let Some(inst_assoc_cid) = resolve_clause_with_signed_units_partial(
                pat.cid,
                &sg_units,
                max_arena,
                sym_sorts,
                arena,
            ) else {
                continue;
            };
            let inst_cl = arena.get(inst_assoc_cid);
            if inst_cl.lits.len() != 4 {
                continue;
            }
            let Some(pos_i) = inst_cl.lits.iter().position(|l| l.positive) else {
                continue;
            };
            let FoAtom::Eq(el, er) = &inst_cl.lits[pos_i].atom else {
                continue;
            };
            let op_shape = BinOpShape::ParamDirect {
                op: pat.op_sym,
                param: s_term.clone(),
            };
            let rn = if pat.lhs_is_right { el } else { er };
            let Some((x_t, yz_t)) = op_shape.match_op(rn) else {
                continue;
            };
            let Some((y_t, z_t)) = op_shape.match_op(yz_t) else {
                continue;
            };
            let (FoTerm::Var(vx), FoTerm::Var(vy), FoTerm::Var(vz)) = (x_t, y_t, z_t) else {
                continue;
            };
            let xyz = [*vx, *vy, *vz];
            let mut order = [0usize; 3];
            let mut nk = 0usize;
            let mut ok = true;
            for (i, lit) in inst_cl.lits.iter().enumerate() {
                if i == pos_i {
                    continue;
                }
                if !lit.positive {
                    if let FoAtom::Pred(p, a) = &lit.atom {
                        if *p == pat.mem_pred && a.len() == 2 && a[1] == carrier {
                            if let FoTerm::Var(v) = a[0] {
                                if let Some(slot) = xyz.iter().position(|&vv| vv == v) {
                                    order[nk] = slot;
                                    nk += 1;
                                    continue;
                                }
                            }
                        }
                    }
                }
                ok = false;
                break;
            }
            if !ok || nk != 3 {
                continue;
            }

            // Companion commutativity, closure, and left/right identity axioms with arbitrary
            // signed unary structure guards `±H_i(S)`.
            let mut comm_cid = None;
            let mut closure_cid = None;
            let mut id_term: Option<FoTerm> = None;
            let mut left_id_cid = None;
            let mut right_id_cid = None;
            for &cid in input_cids {
                if arena.len() >= max_arena {
                    break;
                }
                let cl = arena.get(cid);
                if !(3..=9).contains(&cl.lits.len()) {
                    continue;
                }
                // Identify the unique target positive literal (`Eq` or `mem_pred(op(S, X, Y), car(S))`).
                let target_idx = cl.lits.iter().position(|l| {
                    l.positive
                        && match &l.atom {
                            FoAtom::Eq(_, _) => true,
                            FoAtom::Pred(p, a) => *p == pat.mem_pred && a.len() == 2,
                        }
                });
                let Some(ti) = target_idx else {
                    continue;
                };
                // Partition remaining literals into signed unary structure guards on one `sv`
                // and negative binary membership guards `~mem_pred(v, car_pat)`.
                let mut sv_opt: Option<VarId> = None;
                let mut c_sg: Vec<(usize, SymId, bool)> = Vec::new();
                let mut c_mg: Vec<(VarId, FoTerm)> = Vec::new();
                let mut cl_ok = true;
                for (i, lit) in cl.lits.iter().enumerate() {
                    if i == ti {
                        continue;
                    }
                    let FoAtom::Pred(p, a) = &lit.atom else {
                        cl_ok = false;
                        break;
                    };
                    if a.len() == 1 {
                        let FoTerm::Var(sv) = a[0] else {
                            cl_ok = false;
                            break;
                        };
                        if sv_opt.is_none_or(|prev| prev == sv) {
                            sv_opt = Some(sv);
                            c_sg.push((i, *p, !lit.positive));
                        } else {
                            cl_ok = false;
                            break;
                        }
                    } else if !lit.positive && a.len() == 2 && *p == pat.mem_pred {
                        let FoTerm::Var(xv) = a[0] else {
                            cl_ok = false;
                            break;
                        };
                        c_mg.push((xv, a[1].clone()));
                    } else {
                        cl_ok = false;
                        break;
                    }
                }
                let Some(sv) = sv_opt else {
                    continue;
                };
                if !cl_ok || c_sg.is_empty() || !(1..=2).contains(&c_mg.len()) {
                    continue;
                }
                let mut c_sg_units = Vec::with_capacity(c_sg.len());
                let mut all_c_sg = true;
                for &(li, pred, need_pos) in &c_sg {
                    if let Some(&ucid) = unary_units.get(&(pred, need_pos, s_term.clone())) {
                        c_sg_units.push((li, ucid));
                    } else {
                        all_c_sg = false;
                        break;
                    }
                }
                if !all_c_sg {
                    continue;
                }
                let mut st = FoSubst::new();
                st.bindings.push((sv, s_term.clone()));
                if !c_mg.iter().all(|(_, cp)| st.apply_term(cp) == carrier) {
                    continue;
                }
                match &cl.lits[ti].atom {
                    FoAtom::Pred(pp, pa)
                        if closure_cid.is_none()
                            && *pp == pat.mem_pred
                            && c_mg.len() == 2
                            && c_mg[0].0 != c_mg[1].0
                            && st.apply_term(&pa[1]) == carrier =>
                    {
                        let head_op = st.apply_term(&pa[0]);
                        if let Some((FoTerm::Var(ax), FoTerm::Var(ay))) = op_shape.match_op(&head_op)
                        {
                            let ord = if c_mg[0].0 == *ax && c_mg[1].0 == *ay {
                                Some([0, 1])
                            } else if c_mg[0].0 == *ay && c_mg[1].0 == *ax {
                                Some([1, 0])
                            } else {
                                None
                            };
                            if let Some(ord) = ord {
                                if let Some(rc) = resolve_clause_with_signed_units_partial(
                                    cid,
                                    &c_sg_units,
                                    max_arena,
                                    sym_sorts,
                                    arena,
                                ) {
                                    closure_cid = Some((rc, ord));
                                }
                            }
                        }
                    }
                    FoAtom::Eq(il, ir) if c_mg.len() == 2 && c_mg[0].0 != c_mg[1].0 && comm_cid.is_none() => {
                        let ls = st.apply_term(il);
                        let rs = st.apply_term(ir);
                        if let (Some((FoTerm::Var(ax), FoTerm::Var(ay))), Some((FoTerm::Var(bx), FoTerm::Var(by)))) =
                            (op_shape.match_op(&ls), op_shape.match_op(&rs))
                        {
                            if ax == by && ay == bx && ax != ay {
                                let ord = if c_mg[0].0 == *ax && c_mg[1].0 == *ay {
                                    Some([0, 1])
                                } else if c_mg[0].0 == *ay && c_mg[1].0 == *ax {
                                    Some([1, 0])
                                } else {
                                    None
                                };
                                if let Some(ord) = ord {
                                    if let Some(rc) = resolve_clause_with_signed_units_partial(
                                        cid,
                                        &c_sg_units,
                                        max_arena,
                                        sym_sorts,
                                        arena,
                                    ) {
                                        comm_cid = Some((rc, ord));
                                    }
                                }
                            }
                        }
                    }
                    FoAtom::Eq(il, ir) if c_mg.len() == 1 => {
                        let xv = c_mg[0].0;
                        let ls = st.apply_term(il);
                        let rs = st.apply_term(ir);
                        for (lhs, rhs, lhs_is_op) in [(&ls, &rs, true), (&rs, &ls, false)] {
                            if *rhs != FoTerm::Var(xv) {
                                continue;
                            }
                            let Some((a0, a1)) = op_shape.match_op(lhs) else {
                                continue;
                            };
                            let is_left = *a1 == FoTerm::Var(xv) && a0.is_ground();
                            let is_right = *a0 == FoTerm::Var(xv) && a1.is_ground();
                            if !is_left && !is_right {
                                continue;
                            }
                            if let Some(rc) = resolve_clause_with_signed_units_partial(
                                cid,
                                &c_sg_units,
                                max_arena,
                                sym_sorts,
                                arena,
                            ) {
                                if is_left {
                                    id_term = Some(a0.clone());
                                    left_id_cid = Some((rc, lhs_is_op));
                                } else {
                                    id_term = Some(a1.clone());
                                    right_id_cid = Some((rc, lhs_is_op));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }

            out.push(GuardedAlgebra {
                op: op_shape,
                guard: GuardShape::Binary {
                    pred: pat.mem_pred,
                    carrier,
                },
                assoc_cid: inst_assoc_cid,
                assoc_guard_order: order,
                assoc_lhs_is_right: pat.lhs_is_right,
                closure_cid,
                comm_cid,
                id_term,
                left_id_cid,
                right_id_cid,
                neg_sym: None,
                neg_closure_cid: None,
                left_inv_cid: None,
                right_inv_cid: None,
                neg_dist_cid: None,
                ground_inv_pairs: Vec::new(),
            });
        }
    }
    out
}

/// Apply one guarded `assoc` step at `path` inside `(target_cid, target_lit, arg_index)`:
/// - `to_right = true`: `op(op(a, b), c) -> op(a, op(b, c))`
/// - `to_right = false`: `op(a, op(b, c)) -> op(op(a, b), c)`
fn apply_assoc_step(
    alg: &GuardedAlgebra,
    oracle: &mut GuardOracle<'_>,
    target_cid: ClauseId,
    target_lit: usize,
    arg_index: usize,
    path: &[usize],
    to_right: bool,
) -> Option<ClauseId> {
    let sub =
        get_clause_arg_subterm(oracle.arena, target_cid, target_lit, arg_index, path)?.clone();
    let (a, b, c) = if to_right {
        let (ab, c) = alg.op.match_op(&sub)?;
        let (a, b) = alg.op.match_op(ab)?;
        (a.clone(), b.clone(), c.clone())
    } else {
        let (a, bc) = alg.op.match_op(&sub)?;
        let (b, c) = alg.op.match_op(bc)?;
        (a.clone(), b.clone(), c.clone())
    };
    let ga = oracle.ensure(&a, 0)?;
    let gb = oracle.ensure(&b, 0)?;
    let gc = oracle.ensure(&c, 0)?;
    let gs = [ga, gb, gc];
    let ordered = [
        gs[alg.assoc_guard_order[0]],
        gs[alg.assoc_guard_order[1]],
        gs[alg.assoc_guard_order[2]],
    ];
    let eq_cid = instantiate_guarded_eq(alg.assoc_cid, &ordered, oracle.sym_sorts, oracle.arena)?;
    let lhs_to_rhs = if to_right {
        !alg.assoc_lhs_is_right
    } else {
        alg.assoc_lhs_is_right
    };
    demod_ground_step(
        target_cid,
        target_lit,
        arg_index,
        path,
        eq_cid,
        lhs_to_rhs,
        oracle.arena,
    )
}

fn apply_comm_step(
    alg: &GuardedAlgebra,
    oracle: &mut GuardOracle<'_>,
    target_cid: ClauseId,
    target_lit: usize,
    arg_index: usize,
    path: &[usize],
) -> Option<ClauseId> {
    let (comm_cid, order) = alg.comm_cid?;
    let sub =
        get_clause_arg_subterm(oracle.arena, target_cid, target_lit, arg_index, path)?.clone();
    let (a, b) = alg.op.match_op(&sub)?;
    let ga = oracle.ensure(a, 0)?;
    let gb = oracle.ensure(b, 0)?;
    let gs = [ga, gb];
    let ordered = [gs[order[0]], gs[order[1]]];
    let eq_cid = instantiate_guarded_eq(comm_cid, &ordered, oracle.sym_sorts, oracle.arena)?;
    demod_ground_step(
        target_cid,
        target_lit,
        arg_index,
        path,
        eq_cid,
        true,
        oracle.arena,
    )
}

fn get_clause_arg_subterm<'a>(
    arena: &'a ClauseArena,
    cid: ClauseId,
    lit_idx: usize,
    arg_index: usize,
    path: &[usize],
) -> Option<&'a FoTerm> {
    let cl = arena.get(cid);
    let root = match &cl.lits.get(lit_idx)?.atom {
        FoAtom::Eq(l, r) => {
            if arg_index == 0 {
                l
            } else if arg_index == 1 {
                r
            } else {
                return None;
            }
        }
        FoAtom::Pred(_, args) => args.get(arg_index)?,
    };
    subterm_at_path(root, path)
}

/// Extend `path` into the left or right operand of `BinOpShape`.
fn child_path(op: &BinOpShape, base: &[usize], right: bool) -> Vec<usize> {
    let mut p = base.to_vec();
    match op {
        BinOpShape::Direct { .. } => {
            p.push(usize::from(right));
        }
        BinOpShape::Carrier { .. } => {
            p.push(1); // pair argument of `app`
            p.push(usize::from(right));
        }
        BinOpShape::ParamDirect { .. } => {
            p.push(1 + usize::from(right));
        }
    }
    p
}

/// Normalize a ground `op`/`neg` term inside `(cid, lit_idx, arg_index, base_path)` into
/// canonical right-associated, sorted (if comm), inverse/identity-cancelled form!
fn normalize_guarded_term_in_clause(
    alg: &GuardedAlgebra,
    oracle: &mut GuardOracle<'_>,
    mut cid: ClauseId,
    lit_idx: usize,
    arg_index: usize,
    base_path: &[usize],
    steps_left: &mut usize,
) -> ClauseId {
    // Phase 1: Distribute `neg(op(a, b)) -> op(neg(a), neg(b))` recursively.
    if let (Some(ns), Some((nd_cid, nd_ord, lhs_is_neg_op, _anti))) =
        (alg.neg_sym, alg.neg_dist_cid)
    {
        loop {
            if *steps_left == 0 {
                return cid;
            }
            let Some(root) =
                get_clause_arg_subterm(oracle.arena, cid, lit_idx, arg_index, base_path)
            else {
                return cid;
            };
            // Find leftmost `neg(op(a, b))` inside `root`.
            fn find_neg_op(
                op: &BinOpShape,
                ns: SymId,
                t: &FoTerm,
                cur: &mut Vec<usize>,
            ) -> Option<(Vec<usize>, FoTerm, FoTerm)> {
                if let FoTerm::App(s, args) = t {
                    if *s == ns && args.len() == 1 {
                        if let Some((a, b)) = op.match_op(&args[0]) {
                            return Some((cur.clone(), a.clone(), b.clone()));
                        }
                    }
                    for (i, ch) in args.iter().enumerate() {
                        cur.push(i);
                        if let Some(found) = find_neg_op(op, ns, ch, cur) {
                            return Some(found);
                        }
                        cur.pop();
                    }
                }
                None
            }
            let mut cur_p = base_path.to_vec();
            let Some((p, a, b)) = find_neg_op(&alg.op, ns, root, &mut cur_p) else {
                break;
            };
            let (Some(ga), Some(gb)) = (oracle.ensure(&a, 0), oracle.ensure(&b, 0)) else {
                break;
            };
            let gs = [ga, gb];
            let ordered = [gs[nd_ord[0]], gs[nd_ord[1]]];
            let Some(eq_cid) =
                instantiate_guarded_eq(nd_cid, &ordered, oracle.sym_sorts, oracle.arena)
            else {
                break;
            };
            let Some(next_cid) = demod_ground_step(
                cid,
                lit_idx,
                arg_index,
                &p,
                eq_cid,
                lhs_is_neg_op,
                oracle.arena,
            ) else {
                break;
            };
            cid = next_cid;
            *steps_left -= 1;
        }
    }

    // Outer loop: right-associate -> sort (if comm) -> cancel inv/id -> repeat until fixed point!
    for _round in 0..8 {
        let mut changed = false;

        // Phase 2: Right-associate every `op(op(a, b), c) -> op(a, op(b, c))` along the spine!
        loop {
            if *steps_left == 0 {
                return cid;
            }
            let Some(root) =
                get_clause_arg_subterm(oracle.arena, cid, lit_idx, arg_index, base_path)
            else {
                return cid;
            };
            // Walk right spine looking for a left child that is itself `op`.
            let mut p = base_path.to_vec();
            let mut cur = root;
            let mut found_path = None;
            while let Some((l, r)) = alg.op.match_op(cur) {
                if alg.op.match_op(l).is_some() {
                    found_path = Some(p);
                    break;
                }
                p = child_path(&alg.op, &p, true);
                cur = r;
            }
            let Some(fp) = found_path else {
                break;
            };
            let Some(next_cid) = apply_assoc_step(alg, oracle, cid, lit_idx, arg_index, &fp, true)
            else {
                break;
            };
            cid = next_cid;
            *steps_left -= 1;
            changed = true;
        }

        // Phase 3: If commutative, bubble-sort the right-associated leaf chain so `a` and `neg(a)`
        // become adjacent (`key(t) = (base_atom, is_neg)` or flipped when only `left_inv` exists).
        if alg.comm_cid.is_some() {
            let neg_first = alg.right_inv_cid.is_none() && alg.left_inv_cid.is_some();
            let leaf_key = |t: &FoTerm| -> (FoTerm, bool) {
                if let Some(ns) = alg.neg_sym {
                    if let FoTerm::App(s, args) = t {
                        if *s == ns && args.len() == 1 {
                            return (args[0].clone(), !neg_first);
                        }
                    }
                }
                (t.clone(), neg_first)
            };
            let mut pass_swapped = true;
            let mut bubble_guard = 0usize;
            while pass_swapped && bubble_guard < 48 && *steps_left >= 3 {
                pass_swapped = false;
                bubble_guard += 1;
                let mut cur_path = base_path.to_vec();
                loop {
                    if *steps_left < 3 {
                        break;
                    }
                    let Some(sub) =
                        get_clause_arg_subterm(oracle.arena, cid, lit_idx, arg_index, &cur_path)
                    else {
                        break;
                    };
                    let Some((x_i, rest)) = alg.op.match_op(sub) else {
                        break;
                    };
                    if let Some((x_next, _tail)) = alg.op.match_op(rest) {
                        if leaf_key(x_i) > leaf_key(x_next) {
                            // `x_i + (x_next + tail)` -> `(x_i + x_next) + tail` -> `(x_next + x_i) + tail` -> `x_next + (x_i + tail)`
                            let left_p = child_path(&alg.op, &cur_path, false);
                            let next1 = apply_assoc_step(
                                alg, oracle, cid, lit_idx, arg_index, &cur_path, false,
                            );
                            let next2 = next1.and_then(|c1| {
                                apply_comm_step(alg, oracle, c1, lit_idx, arg_index, &left_p)
                            });
                            let next3 = next2.and_then(|c2| {
                                apply_assoc_step(
                                    alg, oracle, c2, lit_idx, arg_index, &cur_path, true,
                                )
                            });
                            if let Some(c3) = next3 {
                                cid = c3;
                                *steps_left -= 3;
                                pass_swapped = true;
                                changed = true;
                            } else {
                                break;
                            }
                        }
                        cur_path = child_path(&alg.op, &cur_path, true);
                    } else {
                        // Last pair `x_i + x_{i+1}` -> 1 comm step!
                        if leaf_key(x_i) > leaf_key(rest) {
                            if let Some(c1) =
                                apply_comm_step(alg, oracle, cid, lit_idx, arg_index, &cur_path)
                            {
                                cid = c1;
                                *steps_left -= 1;
                                pass_swapped = true;
                                changed = true;
                            }
                        }
                        break;
                    }
                }
            }
        }

        // Phase 4: Cancel adjacent inverse pairs (`a + neg(a) -> e`, `neg(a) + a -> e`, or ground pairs)
        // and strip identity elements (`e + x -> x`, `x + e -> x`).
        if alg.id_term.is_some() {
            let id_t = alg.id_term.clone().unwrap();
            let mut cur_path = base_path.to_vec();
            while *steps_left >= 3 {
                let Some(sub) =
                    get_clause_arg_subterm(oracle.arena, cid, lit_idx, arg_index, &cur_path)
                        .cloned()
                else {
                    break;
                };
                let Some((x_i, rest)) = alg.op.match_op(&sub) else {
                    break;
                };
                // 4a. Identity on left (`e + rest -> rest`)
                if *x_i == id_t {
                    if let Some((lid_cid, lhs_is_op)) = alg.left_id_cid {
                        if let Some(gr) = oracle.ensure(rest, 0) {
                            if let Some(eq_cid) =
                                instantiate_guarded_eq(lid_cid, &[gr], oracle.sym_sorts, oracle.arena)
                            {
                                if let Some(nc) = demod_ground_step(
                                    cid,
                                    lit_idx,
                                    arg_index,
                                    &cur_path,
                                    eq_cid,
                                    lhs_is_op,
                                    oracle.arena,
                                ) {
                                    cid = nc;
                                    *steps_left -= 1;
                                    changed = true;
                                    continue;
                                }
                            }
                        }
                    } else if let (Some(_), Some((rid_cid, rhs_is_op))) =
                        (alg.comm_cid, alg.right_id_cid)
                    {
                        if let Some(c1) =
                            apply_comm_step(alg, oracle, cid, lit_idx, arg_index, &cur_path)
                        {
                            if let Some(gr) = oracle.ensure(rest, 0) {
                                if let Some(eq_cid) =
                                    instantiate_guarded_eq(rid_cid, &[gr], oracle.sym_sorts, oracle.arena)
                                {
                                    if let Some(nc) = demod_ground_step(
                                        c1,
                                        lit_idx,
                                        arg_index,
                                        &cur_path,
                                        eq_cid,
                                        rhs_is_op,
                                        oracle.arena,
                                    ) {
                                        cid = nc;
                                        *steps_left -= 2;
                                        changed = true;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                // 4b. Identity on right (`x_i + e -> x_i`)
                if *rest == id_t {
                    if let Some((rid_cid, lhs_is_op)) = alg.right_id_cid {
                        if let Some(gx) = oracle.ensure(x_i, 0) {
                            if let Some(eq_cid) =
                                instantiate_guarded_eq(rid_cid, &[gx], oracle.sym_sorts, oracle.arena)
                            {
                                if let Some(nc) = demod_ground_step(
                                    cid,
                                    lit_idx,
                                    arg_index,
                                    &cur_path,
                                    eq_cid,
                                    lhs_is_op,
                                    oracle.arena,
                                ) {
                                    cid = nc;
                                    *steps_left -= 1;
                                    changed = true;
                                    break;
                                }
                            }
                        }
                    } else if let (Some(_), Some((lid_cid, lhs_is_op))) =
                        (alg.comm_cid, alg.left_id_cid)
                    {
                        if let Some(c1) =
                            apply_comm_step(alg, oracle, cid, lit_idx, arg_index, &cur_path)
                        {
                            if let Some(gx) = oracle.ensure(x_i, 0) {
                                if let Some(eq_cid) =
                                    instantiate_guarded_eq(lid_cid, &[gx], oracle.sym_sorts, oracle.arena)
                                {
                                    if let Some(nc) = demod_ground_step(
                                        c1,
                                        lit_idx,
                                        arg_index,
                                        &cur_path,
                                        eq_cid,
                                        lhs_is_op,
                                        oracle.arena,
                                    ) {
                                        cid = nc;
                                        *steps_left -= 2;
                                        changed = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                // 4c. Adjacent inverse cancellation: check `(x_i, x_next)`!
                let (x_next, has_tail) = match alg.op.match_op(rest) {
                    Some((xn, _)) => (xn.clone(), true),
                    None => (rest.clone(), false),
                };
                let inv_eq = find_inverse_eq(alg, oracle, x_i, &x_next);
                if let Some((inv_eq_cid, inv_l2r)) = inv_eq {
                    if !has_tail {
                        if let Some(nc) = demod_ground_step(
                            cid,
                            lit_idx,
                            arg_index,
                            &cur_path,
                            inv_eq_cid,
                            inv_l2r,
                            oracle.arena,
                        ) {
                            cid = nc;
                            *steps_left -= 1;
                            changed = true;
                            break;
                        }
                    } else {
                        let left_p = child_path(&alg.op, &cur_path, false);
                        let c1 = apply_assoc_step(
                            alg, oracle, cid, lit_idx, arg_index, &cur_path, false,
                        );
                        let c2 = c1.and_then(|c| {
                            demod_ground_step(
                                c,
                                lit_idx,
                                arg_index,
                                &left_p,
                                inv_eq_cid,
                                inv_l2r,
                                oracle.arena,
                            )
                        });
                        if let Some(c2) = c2 {
                            cid = c2;
                            *steps_left -= 2;
                            changed = true;
                            continue;
                        }
                    }
                }
                if !has_tail {
                    break;
                }
                cur_path = child_path(&alg.op, &cur_path, true);
            }
        }

        if !changed {
            break;
        }
    }
    cid
}

/// Produce a ground unit equality `op(a, b) = e` (or `e = op(a, b)`) if `a, b` are inverses.
fn find_inverse_eq(
    alg: &GuardedAlgebra,
    oracle: &mut GuardOracle<'_>,
    a: &FoTerm,
    b: &FoTerm,
) -> Option<(ClauseId, bool)> {
    // Check explicit ground inverse pairs `op(a, b) = e`.
    for (pa, pb, cid, l2r) in &alg.ground_inv_pairs {
        if pa == a && pb == b {
            return Some((*cid, *l2r));
        }
    }
    let ns = alg.neg_sym?;
    // `a + neg(a) = e`
    if let FoTerm::App(s, args) = b {
        if *s == ns && args.len() == 1 && args[0] == *a {
            if let Some((ric, l2r)) = alg.right_inv_cid {
                let ga = oracle.ensure(a, 0)?;
                let eq_cid = instantiate_guarded_eq(ric, &[ga], oracle.sym_sorts, oracle.arena)?;
                return Some((eq_cid, l2r));
            }
        }
    }
    // `neg(b) + b = e`
    if let FoTerm::App(s, args) = a {
        if *s == ns && args.len() == 1 && args[0] == *b {
            if let Some((lic, l2r)) = alg.left_inv_cid {
                let gb = oracle.ensure(b, 0)?;
                let eq_cid = instantiate_guarded_eq(lic, &[gb], oracle.sym_sorts, oracle.arena)?;
                return Some((eq_cid, l2r));
            }
        }
    }
    None
}

/// Bounded guarded-associativity + identity/inverse BFS for closure-free groups.
/// Searches from `start_term` toward `target_term` applying ONLY guarded `assoc`, `left_id`,
/// `right_id`, and `ground_inv_pairs` where every required guard is already proved in `oracle`.
fn try_guarded_assoc_bfs_bridge(
    alg: &GuardedAlgebra,
    oracle: &mut GuardOracle<'_>,
    goal_cid: ClauseId,
    arg_index: usize,
    start_term: &FoTerm,
    target_term: &FoTerm,
) -> Option<ClauseId> {
    if start_term == target_term {
        return Some(goal_cid);
    }
    #[derive(Clone)]
    enum BfsStep {
        Assoc(Vec<usize>, bool),
        GroundInv(Vec<usize>, ClauseId, bool),
        LeftId(Vec<usize>, ClauseId, bool, FoTerm),
        RightId(Vec<usize>, ClauseId, bool, FoTerm),
    }

    let mut visited: HashMap<FoTerm, Option<(FoTerm, BfsStep)>> = HashMap::new();
    let mut queue: VecDeque<FoTerm> = VecDeque::new();
    visited.insert(start_term.clone(), None);
    queue.push_back(start_term.clone());

    let mut found = false;
    while let Some(cur) = queue.pop_front() {
        if visited.len() >= MAX_BFS_STATES {
            break;
        }
        // Enumerate all subterm positions inside `cur`.
        let mut stack: Vec<(Vec<usize>, &FoTerm)> = vec![(Vec::new(), &cur)];
        let mut neighbors: Vec<(FoTerm, BfsStep)> = Vec::new();
        while let Some((p, sub)) = stack.pop() {
            if let Some((l, r)) = alg.op.match_op(sub) {
                // Ground inverse cancellation `op(l, r) -> e`
                if let Some(id_t) = &alg.id_term {
                    for (pa, pb, icid, l2r) in &alg.ground_inv_pairs {
                        if pa == l && pb == r {
                            neighbors.push((
                                replace_at_path(&cur, &p, id_t.clone()),
                                BfsStep::GroundInv(p.clone(), *icid, *l2r),
                            ));
                        }
                    }
                    // Left/right identity `op(e, r) -> r`, `op(l, e) -> l`
                    if l == id_t {
                        if let Some((lid_cid, l2r)) = alg.left_id_cid {
                            if oracle.proofs.contains_key(r) {
                                neighbors.push((
                                    replace_at_path(&cur, &p, r.clone()),
                                    BfsStep::LeftId(p.clone(), lid_cid, l2r, r.clone()),
                                ));
                            }
                        }
                    }
                    if r == id_t {
                        if let Some((rid_cid, l2r)) = alg.right_id_cid {
                            if oracle.proofs.contains_key(l) {
                                neighbors.push((
                                    replace_at_path(&cur, &p, l.clone()),
                                    BfsStep::RightId(p.clone(), rid_cid, l2r, l.clone()),
                                ));
                            }
                        }
                    }
                }
                // Guarded assoc left-to-right: `(a * b) * c -> a * (b * c)`
                if let Some((a, b)) = alg.op.match_op(l) {
                    if oracle.proofs.contains_key(a)
                        && oracle.proofs.contains_key(b)
                        && oracle.proofs.contains_key(r)
                    {
                        let rep = alg.op.build(a.clone(), alg.op.build(b.clone(), r.clone()));
                        neighbors.push((
                            replace_at_path(&cur, &p, rep),
                            BfsStep::Assoc(p.clone(), true),
                        ));
                    }
                }
                // Guarded assoc right-to-left: `a * (b * c) -> (a * b) * c`
                if let Some((b, c)) = alg.op.match_op(r) {
                    if oracle.proofs.contains_key(l)
                        && oracle.proofs.contains_key(b)
                        && oracle.proofs.contains_key(c)
                    {
                        let rep = alg.op.build(alg.op.build(l.clone(), b.clone()), c.clone());
                        neighbors.push((
                            replace_at_path(&cur, &p, rep),
                            BfsStep::Assoc(p.clone(), false),
                        ));
                    }
                }
            }
            if let FoTerm::App(_, args) = sub {
                for (i, a) in args.iter().enumerate() {
                    let mut cp = p.clone();
                    cp.push(i);
                    stack.push((cp, a));
                }
            }
        }
        for (nxt, step) in neighbors {
            if visited.contains_key(&nxt) {
                continue;
            }
            let hit = nxt == *target_term;
            visited.insert(nxt.clone(), Some((cur.clone(), step)));
            if hit {
                found = true;
                break;
            }
            if visited.len() < MAX_BFS_STATES {
                queue.push_back(nxt);
            }
        }
        if found {
            break;
        }
    }
    if !found {
        return None;
    }
    // Reconstruct path of steps from `start_term` to `target_term`.
    let mut steps: Vec<BfsStep> = Vec::new();
    let mut cur = target_term.clone();
    while let Some(Some((prev, step))) = visited.get(&cur) {
        steps.push(step.clone());
        cur = prev.clone();
    }
    steps.reverse();
    let mut cid = goal_cid;
    for step in steps {
        cid = match step {
            BfsStep::Assoc(p, to_right) => {
                apply_assoc_step(alg, oracle, cid, 0, arg_index, &p, to_right)?
            }
            BfsStep::GroundInv(p, icid, l2r) => {
                demod_ground_step(cid, 0, arg_index, &p, icid, l2r, oracle.arena)?
            }
            BfsStep::LeftId(p, lid_cid, l2r, r) => {
                let gr = oracle.ensure(&r, 0)?;
                let eq_cid =
                    instantiate_guarded_eq(lid_cid, &[gr], oracle.sym_sorts, oracle.arena)?;
                demod_ground_step(cid, 0, arg_index, &p, eq_cid, l2r, oracle.arena)?
            }
            BfsStep::RightId(p, rid_cid, l2r, l) => {
                let gl = oracle.ensure(&l, 0)?;
                let eq_cid =
                    instantiate_guarded_eq(rid_cid, &[gl], oracle.sym_sorts, oracle.arena)?;
                demod_ground_step(cid, 0, arg_index, &p, eq_cid, l2r, oracle.arena)?
            }
        };
    }
    Some(cid)
}

/// Run the Tier-2 Guarded AC / Abelian-Group / Carrier-Indexed Group Normalizer fast-path.
/// Returns `Some(SaturationOutcome::Refuted { .. })` when it directly refutes the problem,
/// or `None` immediately (zero work wasted!) if no guarded associative algebra is present.
pub(super) fn run_guarded_ac_pass<G: Clone + Ord>(
    inputs: &[RawInputClause],
    surviving: &[usize],
    table: &SymTable<G>,
    budget: &mut BudgetTracker,
) -> Option<SaturationOutcome> {
    if surviving.len() > 384 || budget.remaining_work() < 64 {
        return None;
    }

    let mut arena = ClauseArena::new();
    let mut input_cids: Vec<ClauseId> = Vec::with_capacity(surviving.len());
    for &idx in surviving {
        let inp = &inputs[idx];
        let cid = arena.alloc(
            inp.lits.clone(),
            StepOrigin::Input(inp.meta.clone()),
            0,
            if inp.meta.is_conjecture { 0 } else { 1 },
        );
        input_cids.push(cid);
    }

    // 1. Detect all guarded associative algebras (direct OR carrier-indexed).
    let mut algebras: Vec<(GuardedAlgebra, ExtraUnaryClosures, ExtraBinaryClosures)> = Vec::new();
    let mut seen_direct: HashSet<(SymId, SymId)> = HashSet::new();
    for &cid in &input_cids {
        if let Some((op_sym, guard_sym, order, lhs_is_right)) = match_direct_assoc(arena.get(cid)) {
            if seen_direct.insert((op_sym, guard_sym)) {
                algebras.push(build_direct_algebra(
                    op_sym,
                    guard_sym,
                    cid,
                    order,
                    lhs_is_right,
                    &input_cids,
                    &arena,
                ));
            }
        }
    }
    let meta = table.snapshot_meta();
    let sym_sorts = meta.ret_sorts();
    for calg in build_carrier_algebras(&input_cids, sym_sorts, &mut arena) {
        algebras.push((calg, Vec::new(), Vec::new()));
    }
    let pd_max_arena = arena
        .len()
        .saturating_add(budget.max_clauses().clamp(512, 4_096));
    for palg in build_param_direct_algebras(&input_cids, sym_sorts, pd_max_arena, &mut arena) {
        algebras.push((palg, Vec::new(), Vec::new()));
    }
    if algebras.is_empty() {
        return None;
    }

    let mut work_used = 1usize;
    if !budget.consume_work(1) {
        return None;
    }

    // Seed cross-predicate Horn guard and ground-equality units (`in(X, ω) => S(eps(X))`)
    // so GuardOracle immediately knows derived guards like `S(eps(bday(c2)))`!
    let is_skolem: Vec<bool> = (0..table.len())
        .map(|i| table.is_skolem(SymId(i as u32)))
        .collect();
    let seed_max_arena = arena
        .len()
        .saturating_add(budget.max_clauses().saturating_mul(2).clamp(512, 8_192));
    let Ok(seeded_cids) = seed_horn_guard_and_eq_units(
        &input_cids,
        &is_skolem,
        false,
        seed_max_arena,
        sym_sorts,
        &mut arena,
        |w| {
            if !budget.consume_work(w) {
                return false;
            }
            work_used = work_used.saturating_add(w);
            true
        },
    ) else {
        return None;
    };

    // Collect ground unit equalities for unfolding & guard transfer.
    let mut ground_unit_eqs: Vec<(FoTerm, FoTerm, ClauseId)> = Vec::new();
    let mut neg_unit_cids: Vec<ClauseId> = Vec::new();
    let mut pos_pred_unit_cids: Vec<ClauseId> = Vec::new();
    for &cid in input_cids.iter().chain(seeded_cids.iter()) {
        let cl = arena.get(cid);
        if cl.lits.len() == 1 && cl.lits[0].atom.is_ground() {
            if cl.lits[0].positive {
                match &cl.lits[0].atom {
                    FoAtom::Eq(l, r) if l != r => {
                        ground_unit_eqs.push((l.clone(), r.clone(), cid));
                    }
                    FoAtom::Pred(_, _) => pos_pred_unit_cids.push(cid),
                    _ => {}
                }
            } else {
                neg_unit_cids.push(cid);
            }
        }
    }
    if neg_unit_cids.is_empty() {
        return None;
    }

    for (alg, extra_u, extra_b) in algebras {
        // Seed guard proofs from ground unit predicates matching `alg.guard`.
        let mut proofs: HashMap<FoTerm, ClauseId> = HashMap::new();
        for &cid in &pos_pred_unit_cids {
            if let Some(arg) = alg.guard.match_guard_arg(&arena.get(cid).lits[0].atom) {
                proofs.entry(arg.clone()).or_insert(cid);
            }
        }
        // Propagate guard proofs across ground unit equalities (`G(a)` + `a = b` => `G(b)`).
        for _ in 0..3 {
            let mut added = Vec::new();
            for (l, r, eq_cid) in &ground_unit_eqs {
                if let Some(&gl) = proofs.get(l) {
                    if !proofs.contains_key(r) {
                        if let Some(gr) =
                            demod_ground_step(gl, 0, 0, &[], *eq_cid, true, &mut arena)
                        {
                            added.push((r.clone(), gr));
                        }
                    }
                } else if let Some(&gr) = proofs.get(r) {
                    if !proofs.contains_key(l) {
                        if let Some(gl) =
                            demod_ground_step(gr, 0, 0, &[], *eq_cid, false, &mut arena)
                        {
                            added.push((l.clone(), gl));
                        }
                    }
                }
            }
            if added.is_empty() {
                break;
            }
            for (k, v) in added {
                proofs.entry(k).or_insert(v);
            }
        }

        // Build oriented ground unfolding rules `(from, to, eq_cid, l2r, spine_only)`:
        // 1. `op`-rooted `l` = `op`-rooted `r` where `l` has strictly fewer `op` nodes,
        //    registered FIRST so compound equations like `(f(..) + b) + c5 = ...`
        //    match BEFORE leaf definitions `c5 = ...` rewrite their subterms!
        // 2. Non-`op` term `l` = `op`-rooted term `r`: expand `l -> r` ONLY inside `op`/`neg` spines
        //    (so `c4 = c3 + -c2` never unfolds `c4` inside opaque `bday(c4)`).
        // 3. Non-constant `l` = constant `c` (`inv(c2) -> c5`, `mul(c0, c1) -> c7`): fold anywhere.
        let mut unfold_rules: Vec<(FoTerm, FoTerm, ClauseId, bool, bool)> = Vec::new();
        let mut defined_from: HashSet<FoTerm> = HashSet::new();
        for (l, r, eq_cid) in &ground_unit_eqs {
            if alg.op.match_op(l).is_some() && alg.op.match_op(r).is_some() {
                let lc = count_op_nodes(&alg.op, l);
                let rc = count_op_nodes(&alg.op, r);
                if lc < rc && !defined_from.contains(l) && r.weight() <= 96 {
                    if defined_from.insert(l.clone()) {
                        unfold_rules.push((l.clone(), r.clone(), *eq_cid, true, true));
                    }
                } else if rc < lc
                    && !defined_from.contains(r)
                    && l.weight() <= 96
                    && defined_from.insert(r.clone())
                {
                    unfold_rules.push((r.clone(), l.clone(), *eq_cid, false, true));
                }
            }
        }
        for (l, r, eq_cid) in &ground_unit_eqs {
            let l_is_op = alg.op.match_op(l).is_some();
            let r_is_op = alg.op.match_op(r).is_some();
            if !l_is_op && r_is_op && !term_contains(r, l) && r.weight() <= 64 {
                if defined_from.insert(l.clone()) {
                    unfold_rules.push((l.clone(), r.clone(), *eq_cid, true, true));
                }
            } else if l_is_op
                && !r_is_op
                && !term_contains(l, r)
                && l.weight() <= 64
                && defined_from.insert(r.clone())
            {
                unfold_rules.push((r.clone(), l.clone(), *eq_cid, false, true));
            }
        }
        // Pass 3: fold compound non-`op` terms to constants (`mul(c0, c1) -> c7`, `inv(c2) -> c5`).
        for (l, r, eq_cid) in &ground_unit_eqs {
            let l_is_op = alg.op.match_op(l).is_some();
            let r_is_op = alg.op.match_op(r).is_some();
            let l_is_const = matches!(l, FoTerm::App(_, a) if a.is_empty());
            let r_is_const = matches!(r, FoTerm::App(_, a) if a.is_empty());
            if l_is_const && !r_is_const && !r_is_op && !defined_from.contains(r) {
                if defined_from.insert(r.clone()) {
                    unfold_rules.push((r.clone(), l.clone(), *eq_cid, false, false));
                }
            } else if r_is_const
                && !l_is_const
                && !l_is_op
                && !defined_from.contains(l)
                && defined_from.insert(l.clone())
            {
                unfold_rules.push((l.clone(), r.clone(), *eq_cid, true, false));
            }
        }

        let mut oracle = GuardOracle {
            guard: alg.guard.clone(),
            op: alg.op.clone(),
            closure_cid: alg.closure_cid,
            neg_sym: alg.neg_sym,
            neg_closure_cid: alg.neg_closure_cid,
            extra_unary_closures: extra_u,
            extra_binary_closures: extra_b,
            proofs,
            sym_sorts,
            arena: &mut arena,
        };

        // If `id_term` has no direct input guard `G(e)`, derive `G(e)` soundly from ANY known
        // `G(a)` via closure + inverse (`G(a), G(neg(a)) => G(op(a, neg(a)))` demodulated by
        // `op(a, neg(a)) = e`), so `comm` + `right_id` can cancel `e + rest -> rest + e -> rest`!
        if let Some(id_t) = &alg.id_term {
            if !oracle.proofs.contains_key(id_t) {
                let mut seed_terms: Vec<FoTerm> = oracle.proofs.keys().cloned().collect();
                seed_terms.sort();
                let mut derived_id = None;
                if let Some(ns) = alg.neg_sym {
                    for a in &seed_terms {
                        if let Some((ric, l2r)) = alg.right_inv_cid {
                            let neg_a = FoTerm::app(ns, [a.clone()]);
                            let op_t = alg.op.build(a.clone(), neg_a);
                            if let Some(g_op) = oracle.ensure(&op_t, 0) {
                                if let Some(ga) = oracle.ensure(a, 0) {
                                    if let Some(eq_cid) =
                                        instantiate_guarded_eq(ric, &[ga], oracle.sym_sorts, oracle.arena)
                                    {
                                        if let Some(gid) = demod_ground_step(
                                            g_op,
                                            0,
                                            0,
                                            &[],
                                            eq_cid,
                                            l2r,
                                            oracle.arena,
                                        ) {
                                            derived_id = Some(gid);
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if let Some((lic, l2r)) = alg.left_inv_cid {
                            let neg_a = FoTerm::app(ns, [a.clone()]);
                            let op_t = alg.op.build(neg_a, a.clone());
                            if let Some(g_op) = oracle.ensure(&op_t, 0) {
                                if let Some(ga) = oracle.ensure(a, 0) {
                                    if let Some(eq_cid) =
                                        instantiate_guarded_eq(lic, &[ga], oracle.sym_sorts, oracle.arena)
                                    {
                                        if let Some(gid) = demod_ground_step(
                                            g_op,
                                            0,
                                            0,
                                            &[],
                                            eq_cid,
                                            l2r,
                                            oracle.arena,
                                        ) {
                                            derived_id = Some(gid);
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if derived_id.is_none() {
                    for (pa, pb, eq_cid, l2r) in &alg.ground_inv_pairs {
                        let op_t = alg.op.build(pa.clone(), pb.clone());
                        if let Some(g_op) = oracle.ensure(&op_t, 0) {
                            if let Some(gid) =
                                demod_ground_step(g_op, 0, 0, &[], *eq_cid, *l2r, oracle.arena)
                            {
                                derived_id = Some(gid);
                                break;
                            }
                        }
                    }
                }
                if let Some(gid) = derived_id {
                    oracle.proofs.insert(id_t.clone(), gid);
                }
            }
        }

        // Helper: unfold ground rules in all args of a 1-literal ground clause, then normalize
        // every `op`/`neg`-rooted arg!
        let unfold_and_norm = |mut cid: ClauseId, oracle: &mut GuardOracle<'_>| -> ClauseId {
            let num_args = match &oracle.arena.get(cid).lits[0].atom {
                FoAtom::Eq(_, _) => 2,
                FoAtom::Pred(_, a) => a.len(),
            };
            for arg_idx in 0..num_args {
                // Bounded acyclic unfolding in this arg.
                for _ in 0..MAX_UNFOLD_STEPS {
                    let Some(cur_arg) =
                        get_clause_arg_subterm(oracle.arena, cid, 0, arg_idx, &[]).cloned()
                    else {
                        break;
                    };
                    if cur_arg.weight() > MAX_NORM_WEIGHT {
                        break;
                    }
                    let mut applied = false;
                    for (from, _to, eq_cid, l2r, spine_only) in &unfold_rules {
                        let path_opt = if *spine_only {
                            find_algebraic_unfold_path(&alg.op, alg.neg_sym, &cur_arg, from)
                        } else {
                            find_subterm_path(&cur_arg, from)
                        };
                        if let Some(p) = path_opt {
                            if let Some(nc) =
                                demod_ground_step(cid, 0, arg_idx, &p, *eq_cid, *l2r, oracle.arena)
                            {
                                cid = nc;
                                applied = true;
                                break;
                            }
                        }
                    }
                    if !applied {
                        break;
                    }
                }
                // Normalize `op` / `neg` term if closure exists (or right-associate).
                let mut steps = MAX_NORM_STEPS_PER_TERM;
                cid = normalize_guarded_term_in_clause(
                    &alg,
                    oracle,
                    cid,
                    0,
                    arg_idx,
                    &[],
                    &mut steps,
                );
            }
            cid
        };

        // Normalize every negative unit clause and check for immediate `t != t` refutation!
        let mut norm_neg_units: Vec<ClauseId> = Vec::new();
        for &ncid in &neg_unit_cids {
            work_used += 16;
            if !budget.consume_work(16) {
                return None;
            }
            let norm_cid = unfold_and_norm(ncid, &mut oracle);
            let lit = &oracle.arena.get(norm_cid).lits[0];
            if let FoAtom::Eq(l, r) = &lit.atom {
                if l == r {
                    let empty = oracle.arena.alloc(
                        Vec::new(),
                        StepOrigin::EqualityResolution {
                            parent: norm_cid,
                            lit: 0,
                            mgu: FoSubst::new(),
                        },
                        0,
                        0,
                    );
                    let clauses_gen = oracle.arena.len();
                    drop(oracle);
                    return Some(SaturationOutcome::Refuted {
                        arena,
                        empty_clause: empty,
                        work_used,
                        clauses_generated: clauses_gen,
                    });
                }
                // If no closure axiom (e.g. carrier-indexed group), try bounded
                // guarded-assoc BFS bridging from RHS->LHS and LHS->RHS!
                if alg.closure_cid.is_none() {
                    let l_cl = l.clone();
                    let r_cl = r.clone();
                    let bridged =
                        try_guarded_assoc_bfs_bridge(&alg, &mut oracle, norm_cid, 1, &r_cl, &l_cl)
                            .or_else(|| {
                                try_guarded_assoc_bfs_bridge(
                                    &alg,
                                    &mut oracle,
                                    norm_cid,
                                    0,
                                    &l_cl,
                                    &r_cl,
                                )
                            });
                    if let Some(bcid) = bridged {
                        if let FoAtom::Eq(bl, br) = &oracle.arena.get(bcid).lits[0].atom {
                            if bl == br {
                                let empty = oracle.arena.alloc(
                                    Vec::new(),
                                    StepOrigin::EqualityResolution {
                                        parent: bcid,
                                        lit: 0,
                                        mgu: FoSubst::new(),
                                    },
                                    0,
                                    0,
                                );
                                let clauses_gen = oracle.arena.len();
                                drop(oracle);
                                return Some(SaturationOutcome::Refuted {
                                    arena,
                                    empty_clause: empty,
                                    work_used,
                                    clauses_generated: clauses_gen,
                                });
                            }
                        }
                    }
                }
            }
            norm_neg_units.push(norm_cid);
        }

        // Also normalize positive ground predicate units (e.g. `lt((c2+c5)+eps, (c2+c5)+c4)`!)
        // and check for direct contradiction against any normalized negative predicate unit!
        let mut neg_pred_map: HashMap<FoAtom, ClauseId> = HashMap::new();
        for &ncid in &norm_neg_units {
            let atom = &oracle.arena.get(ncid).lits[0].atom;
            if matches!(atom, FoAtom::Pred(_, _)) {
                neg_pred_map.insert(atom.clone(), ncid);
            }
        }
        if !neg_pred_map.is_empty() {
            let neg_preds: BTreeSet<SymId> = neg_pred_map
                .keys()
                .filter_map(|a| match a {
                    FoAtom::Pred(p, _) => Some(*p),
                    _ => None,
                })
                .collect();
            let mut norm_binary_edges: BTreeMap<SymId, Vec<(FoTerm, FoTerm, ClauseId)>> =
                BTreeMap::new();
            for &pcid in &pos_pred_unit_cids {
                let matches_pred = matches!(
                    &oracle.arena.get(pcid).lits[0].atom,
                    FoAtom::Pred(p, _) if neg_preds.contains(p)
                );
                if !matches_pred {
                    continue;
                }
                work_used += 8;
                if !budget.consume_work(8) {
                    return None;
                }
                let norm_p = unfold_and_norm(pcid, &mut oracle);
                let patom = oracle.arena.get(norm_p).lits[0].atom.clone();
                if let Some(&ncid) = neg_pred_map.get(&patom) {
                    let empty = oracle.arena.alloc(
                        Vec::new(),
                        StepOrigin::Resolution {
                            c1: norm_p,
                            lit1: 0,
                            c2: ncid,
                            lit2: 0,
                            c2_offset: 0,
                            eq_flipped: false,
                            mgu: FoSubst::new(),
                        },
                        0,
                        0,
                    );
                    let clauses_gen = oracle.arena.len();
                    drop(oracle);
                    return Some(SaturationOutcome::Refuted {
                        arena,
                        empty_clause: empty,
                        work_used,
                        clauses_generated: clauses_gen,
                    });
                }
                if let FoAtom::Pred(p, args) = patom {
                    if args.len() == 2 && args[0].is_ground() && args[1].is_ground() {
                        let a0 = args[0].clone();
                        let a1 = args[1].clone();
                        norm_binary_edges
                            .entry(p)
                            .or_default()
                            .push((a0, a1, norm_p));
                    }
                }
            }

            // Guarded/unguarded binary transitivity closure modulo AC normalization:
            // if `R` has a transitivity clause `[~G(X), ~G(Y), ~G(Z),] ~R(X, Y), ~R(Y, Z) => R(X, Z)`
            // and normalized `R`-edges form a path `s = w_0 -> ... -> w_k = t` matching `~R(s, t)`,
            // chain the transitivity clause via `Resolution` and refute `~R(s, t)`!
            if !norm_binary_edges.is_empty() {
                if let Some(empty) = try_guarded_transitivity_refutation(
                    &input_cids,
                    &alg.guard,
                    &norm_neg_units,
                    &norm_binary_edges,
                    &mut oracle,
                ) {
                    let clauses_gen = oracle.arena.len();
                    drop(oracle);
                    return Some(SaturationOutcome::Refuted {
                        arena,
                        empty_clause: empty,
                        work_used,
                        clauses_generated: clauses_gen,
                    });
                }
            }
        }
    }

    None
}

#[derive(Clone, Copy)]
enum TransNegSlot {
    GuardX,
    GuardY,
    GuardZ,
    EdgeXY,
    EdgeYZ,
}

struct GuardedTransRule {
    cid: ClauseId,
    pred: SymId,
    neg_slots: Vec<TransNegSlot>,
}

fn match_guarded_transitivity(
    cid: ClauseId,
    cl: &super::calculus::FoClause,
    guard: &GuardShape,
) -> Option<GuardedTransRule> {
    if !(3..=6).contains(&cl.lits.len()) {
        return None;
    }
    let pos_idx = cl.lits.iter().position(|l| l.positive)?;
    if cl.lits.iter().filter(|l| l.positive).count() != 1 {
        return None;
    }
    let FoAtom::Pred(pred, pargs) = &cl.lits[pos_idx].atom else {
        return None;
    };
    if pargs.len() != 2 {
        return None;
    }
    let (FoTerm::Var(vx), FoTerm::Var(vz)) = (&pargs[0], &pargs[1]) else {
        return None;
    };
    if vx == vz {
        return None;
    }
    // Locate the unique bridging variable `vy` from negative `~pred(vx, vy)` and `~pred(vy, vz)`.
    let mut vy_opt: Option<VarId> = None;
    let mut has_xy = false;
    let mut has_yz = false;
    for (i, l) in cl.lits.iter().enumerate() {
        if i == pos_idx {
            continue;
        }
        if let FoAtom::Pred(p, args) = &l.atom {
            if p == pred && args.len() == 2 {
                if let (FoTerm::Var(a), FoTerm::Var(b)) = (&args[0], &args[1]) {
                    if a == vx && b != vx && b != vz && !has_xy {
                        if vy_opt.is_none_or(|y| y == *b) {
                            vy_opt = Some(*b);
                            has_xy = true;
                        }
                    } else if b == vz
                        && a != vx
                        && a != vz
                        && !has_yz
                        && vy_opt.is_none_or(|y| y == *a)
                    {
                        vy_opt = Some(*a);
                        has_yz = true;
                    }
                }
            }
        }
    }
    let vy = vy_opt?;
    if !has_xy || !has_yz {
        return None;
    }
    let mut neg_slots = Vec::with_capacity(cl.lits.len() - 1);
    let mut seen_xy = false;
    let mut seen_yz = false;
    for (i, l) in cl.lits.iter().enumerate() {
        if i == pos_idx {
            continue;
        }
        let FoAtom::Pred(p, args) = &l.atom else {
            return None;
        };
        if p == pred && args.len() == 2 {
            if args[0] == FoTerm::Var(*vx) && args[1] == FoTerm::Var(vy) && !seen_xy {
                seen_xy = true;
                neg_slots.push(TransNegSlot::EdgeXY);
                continue;
            }
            if args[0] == FoTerm::Var(vy) && args[1] == FoTerm::Var(*vz) && !seen_yz {
                seen_yz = true;
                neg_slots.push(TransNegSlot::EdgeYZ);
                continue;
            }
            return None;
        }
        let gv = match guard {
            GuardShape::Unary(gp) if p == gp && args.len() == 1 => match args[0] {
                FoTerm::Var(v) => v,
                _ => return None,
            },
            GuardShape::Binary { pred: mp, carrier }
                if p == mp && args.len() == 2 && &args[1] == carrier =>
            {
                match args[0] {
                    FoTerm::Var(v) => v,
                    _ => return None,
                }
            }
            _ => return None,
        };
        if gv == *vx {
            neg_slots.push(TransNegSlot::GuardX);
        } else if gv == vy {
            neg_slots.push(TransNegSlot::GuardY);
        } else if gv == *vz {
            neg_slots.push(TransNegSlot::GuardZ);
        } else {
            return None;
        }
    }
    if !seen_xy || !seen_yz {
        return None;
    }
    Some(GuardedTransRule {
        cid,
        pred: *pred,
        neg_slots,
    })
}

fn try_guarded_transitivity_refutation(
    input_cids: &[ClauseId],
    guard: &GuardShape,
    norm_neg_units: &[ClauseId],
    norm_binary_edges: &BTreeMap<SymId, Vec<(FoTerm, FoTerm, ClauseId)>>,
    oracle: &mut GuardOracle<'_>,
) -> Option<ClauseId> {
    let mut rules_by_pred: BTreeMap<SymId, GuardedTransRule> = BTreeMap::new();
    for &cid in input_cids {
        if let Some(r) = match_guarded_transitivity(cid, oracle.arena.get(cid), guard) {
            if norm_binary_edges.contains_key(&r.pred) {
                rules_by_pred.entry(r.pred).or_insert(r);
            }
        }
    }
    if rules_by_pred.is_empty() {
        return None;
    }
    for &ncid in norm_neg_units {
        let (pred, goal_l, goal_r) = {
            let cl = oracle.arena.get(ncid);
            let FoAtom::Pred(p, args) = &cl.lits[0].atom else {
                continue;
            };
            if args.len() != 2 || !args[0].is_ground() || !args[1].is_ground() {
                continue;
            }
            (*p, args[0].clone(), args[1].clone())
        };
        let Some(rule) = rules_by_pred.get(&pred) else {
            continue;
        };
        let Some(edges) = norm_binary_edges.get(&pred) else {
            continue;
        };
        let mut adj: BTreeMap<&FoTerm, Vec<(&FoTerm, ClauseId)>> = BTreeMap::new();
        for (u, v, ecid) in edges {
            adj.entry(u).or_default().push((v, *ecid));
        }
        // Bounded deterministic BFS from `goal_l` to `goal_r` (max depth 8, max 128 states).
        let mut parent: BTreeMap<&FoTerm, (&FoTerm, ClauseId)> = BTreeMap::new();
        let mut queue: VecDeque<(&FoTerm, usize)> = VecDeque::new();
        let mut visited: BTreeSet<&FoTerm> = BTreeSet::new();
        visited.insert(&goal_l);
        queue.push_back((&goal_l, 0));
        let mut found = false;
        while let Some((cur, depth)) = queue.pop_front() {
            if depth >= 8 || visited.len() >= 128 {
                continue;
            }
            if let Some(nbrs) = adj.get(cur) {
                for &(next, ecid) in nbrs {
                    if !visited.insert(next) {
                        continue;
                    }
                    parent.insert(next, (cur, ecid));
                    if next == &goal_r {
                        found = true;
                        break;
                    }
                    queue.push_back((next, depth + 1));
                }
            }
            if found {
                break;
            }
        }
        if !found {
            continue;
        }
        // Reconstruct path `w_0 = goal_l -> w_1 -> ... -> w_k = goal_r`.
        let mut path_edges: Vec<(FoTerm, FoTerm, ClauseId)> = Vec::new();
        let mut cursor = &goal_r;
        while cursor != &goal_l {
            let &(prev, ecid) = parent.get(cursor)?;
            path_edges.push((prev.clone(), cursor.clone(), ecid));
            cursor = prev;
        }
        path_edges.reverse();
        if path_edges.len() < 2 {
            continue;
        }
        // Fold left using `rule` (`resolve_horn_with_ground_units`).
        let mut cur_cid = path_edges[0].2;
        let mut ok = true;
        for (mid, next, next_ecid) in path_edges.iter().skip(1) {
            let mut unit_cids: Vec<ClauseId> = Vec::with_capacity(rule.neg_slots.len());
            for &slot in &rule.neg_slots {
                let u = match slot {
                    TransNegSlot::GuardX => oracle.ensure(&goal_l, 0),
                    TransNegSlot::GuardY => oracle.ensure(mid, 0),
                    TransNegSlot::GuardZ => oracle.ensure(next, 0),
                    TransNegSlot::EdgeXY => Some(cur_cid),
                    TransNegSlot::EdgeYZ => Some(*next_ecid),
                };
                if let Some(uc) = u {
                    unit_cids.push(uc);
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                break;
            }
            if let Some(step_cid) = resolve_horn_with_ground_units(
                rule.cid,
                &unit_cids,
                oracle.sym_sorts,
                oracle.arena,
            ) {
                let scl = oracle.arena.get(step_cid);
                if scl.lits.len() == 1 && scl.lits[0].positive {
                    cur_cid = step_cid;
                } else {
                    ok = false;
                    break;
                }
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        if oracle.arena.get(cur_cid).lits[0].atom == oracle.arena.get(ncid).lits[0].atom {
            let empty = oracle.arena.alloc(
                Vec::new(),
                StepOrigin::Resolution {
                    c1: cur_cid,
                    lit1: 0,
                    c2: ncid,
                    lit2: 0,
                    c2_offset: 0,
                    eq_flipped: false,
                    mgu: FoSubst::new(),
                },
                0,
                0,
            );
            return Some(empty);
        }
    }
    None
}

fn find_algebraic_unfold_path(
    op: &BinOpShape,
    neg_sym: Option<SymId>,
    haystack: &FoTerm,
    needle: &FoTerm,
) -> Option<Vec<usize>> {
    if haystack == needle {
        return Some(Vec::new());
    }
    if let Some((l, r)) = op.match_op(haystack) {
        if let Some(sub) = find_algebraic_unfold_path(op, neg_sym, l, needle) {
            let mut p = child_path(op, &[], false);
            p.extend(sub);
            return Some(p);
        }
        if let Some(sub) = find_algebraic_unfold_path(op, neg_sym, r, needle) {
            let mut p = child_path(op, &[], true);
            p.extend(sub);
            return Some(p);
        }
    } else if let (Some(ns), FoTerm::App(s, args)) = (neg_sym, haystack) {
        if *s == ns && args.len() == 1 {
            if let Some(mut sub) = find_algebraic_unfold_path(op, neg_sym, &args[0], needle) {
                sub.insert(0, 0);
                return Some(sub);
            }
        }
    }
    None
}

fn term_contains(haystack: &FoTerm, needle: &FoTerm) -> bool {
    if haystack == needle {
        return true;
    }
    if let FoTerm::App(_, args) = haystack {
        return args.iter().any(|a| term_contains(a, needle));
    }
    false
}

fn find_subterm_path(haystack: &FoTerm, needle: &FoTerm) -> Option<Vec<usize>> {
    if haystack == needle {
        return Some(Vec::new());
    }
    if let FoTerm::App(_, args) = haystack {
        for (i, a) in args.iter().enumerate() {
            if let Some(mut sub) = find_subterm_path(a, needle) {
                sub.insert(0, i);
                return Some(sub);
            }
        }
    }
    None
}

fn count_op_nodes(op: &BinOpShape, t: &FoTerm) -> usize {
    let mut c = usize::from(op.match_op(t).is_some());
    if let FoTerm::App(_, args) = t {
        for a in args {
            c += count_op_nodes(op, a);
        }
    }
    c
}
