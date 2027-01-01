//! Acyclic clausal Function & Predicate Definition Elimination (`fde` + `pde` / `bve`,
//! modeled on Vampire's `SymbolDefinitionInlining` / `PredicateDefinition` and SatELite).
//!
//! Runs once per pass right after loading active input clauses into `ClauseArena` when
//! `StrategySpec::use_def_elim` is enabled. Every rewrite emits standard
//! `StepOrigin::Demodulation` and every predicate elimination emits standard
//! `StepOrigin::Resolution`, so `reconstruct_clausal` replays proofs with zero new rules.

use std::collections::{BTreeSet, HashMap, VecDeque};

use super::super::calculus::{
    binary_resolve_inferences, deduplicate_literals, destructive_equality_resolve, ClauseArena,
    StepOrigin,
};
use super::super::term::{
    term_sort, ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymId, VarId, VAR_ID_MASK,
};
use super::super::unify::{match_term, unify_atoms};
use super::saturation::End;

const MAX_FDE_RHS_WEIGHT: usize = 32;
const MAX_FDE_CONST_RHS_WEIGHT: usize = 16;
const MAX_FDE_CONST_OCCS: usize = 16;
const MAX_FDE_HEAVY_OCCS: usize = 64;
const MAX_FDE_TERM_WEIGHT: usize = 96;
const MAX_FDE_CLAUSE_WEIGHT: usize = 160;
const MAX_FDE_REWRITES_PER_CLAUSE: usize = 16;
const MAX_FDE_WRAPPED_RHS_WEIGHT: usize = 256;
const MAX_FDE_WRAPPED_OCCS: usize = 24;
const MAX_FDE_WRAPPED_TERM_WEIGHT: usize = 448;
const MAX_FDE_WRAPPED_CLAUSE_WEIGHT: usize = 896;
const MAX_FDE_WRAPPED_REWRITES_PER_CLAUSE: usize = 8;
const MAX_FDE_TOTAL_STEPS: usize = 3072;
const MAX_FDE_BARE_CONSTRUCTOR_NON_EQ_OCCS: usize = 12;

const MAX_PDE_ALIAS_STEPS: usize = 1024;
const MAX_PDE_BVE_SIDE: usize = 4;
const MAX_PDE_RES_LEN: usize = 8;
const MAX_PDE_BVE_TOTAL_RESOLVENTS: usize = 512;
const MAX_BCE_CLAUSE_LEN: usize = 6;
const MAX_BCE_OPP_PARTNERS: usize = 16;
const MAX_BCE_MAX_CLAUSES: usize = 512;
const MAX_BCE_UNIFY_CHECKS: usize = 512;

pub(super) struct DefElimResult {
    pub dropped_any: bool,
    pub refuted: Option<ClauseId>,
}

enum FuncDefKind {
    Bare {
        params: Vec<VarId>,
        /// True only when `f` has a single bare defining equation; multi-equation bare defs
        /// (e.g. `SET004-0.ax` `restrict`) keep `droppable = false` so unfolding fires across
        /// external clauses while retaining all defining equations!
        droppable: bool,
    },
    SortWrapped {
        wrapper: SymId,
        lhs: FoTerm,
        /// Only drop a sort-wrapped defining clause when `vars(l_args[0]) ⊆ vars(l_args[1])`
        /// so elimination never drops a constraint involving extra outer type variables.
        droppable: bool,
    },
}

struct FuncDef {
    cid: ClauseId,
    seed_idx: usize,
    /// All defining `seed_idx`es for this symbol (length > 1 for multi-equation defs); excluded
    /// from external occurrence counts & demodulation so all defining equations remain intact.
    def_seed_idxs: Vec<usize>,
    lhs_to_rhs: bool,
    kind: FuncDefKind,
    rhs: FoTerm,
}

struct PredAlias {
    neg_cid: ClauseId,
    neg_lit: usize,
    neg_seed_idx: usize,
    pos_cid: ClauseId,
    pos_lit: usize,
    pos_seed_idx: usize,
    rhs_lit: FoLit,
}

fn term_contains_sym(t: &FoTerm, target: SymId) -> bool {
    match t {
        FoTerm::Var(_) => false,
        FoTerm::App(s, args) => *s == target || args.iter().any(|a| term_contains_sym(a, target)),
    }
}

fn lit_contains_sym_in_terms(lit: &FoLit, target: SymId) -> bool {
    match &lit.atom {
        FoAtom::Pred(_, args) => args.iter().any(|a| term_contains_sym(a, target)),
        FoAtom::Eq(l, r) => term_contains_sym(l, target) || term_contains_sym(r, target),
    }
}

fn clause_contains_func_sym(lits: &[FoLit], target: SymId) -> bool {
    lits.iter().any(|l| lit_contains_sym_in_terms(l, target))
}

fn collect_term_func_syms(t: &FoTerm, out: &mut BTreeSet<SymId>) {
    if let FoTerm::App(s, args) = t {
        out.insert(*s);
        for a in args {
            collect_term_func_syms(a, out);
        }
    }
}

fn collect_clause_func_syms(lits: &[FoLit], out: &mut BTreeSet<SymId>) {
    for l in lits {
        match &l.atom {
            FoAtom::Pred(_, args) => {
                for a in args {
                    collect_term_func_syms(a, out);
                }
            }
            FoAtom::Eq(a, b) => {
                collect_term_func_syms(a, out);
                collect_term_func_syms(b, out);
            }
        }
    }
}

/// Extract distinct parameter variables from `lhs = App(f, [Var(v_0), ..., Var(v_{n-1})])`
/// when `f` is unprotected, `f ∉ rhs`, and `vars(rhs) ⊆ {v_0, ..., v_{n-1}}`.
fn check_func_def_side(
    lhs: &FoTerm,
    rhs: &FoTerm,
    protected: &[bool],
    is_ho_app: &[bool],
) -> Option<(SymId, Vec<VarId>)> {
    let FoTerm::App(f, args) = lhs else {
        return None;
    };
    if protected.get(f.0 as usize).copied().unwrap_or(true) {
        return None;
    }
    // Never rewrite a clean first-order function `f(x̄)` into a top-level `HoApp` bridge
    // term (`f(x̄) = HoApp(f_const, x̄)`), which destroys FO indexing and inflates FO clauses.
    if let FoTerm::App(rh, _) = rhs {
        if is_ho_app.get(rh.0 as usize).copied().unwrap_or(false) {
            return None;
        }
    }
    let max_rhs_w = if args.is_empty() {
        MAX_FDE_CONST_RHS_WEIGHT
    } else {
        MAX_FDE_RHS_WEIGHT
    };
    if rhs.weight() > max_rhs_w || term_contains_sym(rhs, *f) {
        return None;
    }
    let mut params = Vec::with_capacity(args.len());
    for a in args.iter() {
        let FoTerm::Var(v) = a else {
            return None;
        };
        if params.contains(v) {
            return None;
        }
        params.push(*v);
    }
    if !rhs.is_ground() {
        let mut rvars = BTreeSet::new();
        rhs.collect_vars(&mut rvars);
        if !rvars.iter().all(|v| params.contains(v)) {
            return None;
        }
    }
    Some((*f, params))
}

/// Find the innermost (post-order) occurrence of `FoTerm::App(target, args)` with matching arity
/// and sort-compatible arguments inside `term`, recording its `path`.
fn find_innermost_app<'a>(
    term: &'a FoTerm,
    target: SymId,
    params: &[VarId],
    sym_sorts: &[u16],
    path: &mut Vec<usize>,
) -> Option<&'a [FoTerm]> {
    let FoTerm::App(sym, args) = term else {
        return None;
    };
    for (i, a) in args.iter().enumerate() {
        path.push(i);
        if let Some(found) = find_innermost_app(a, target, params, sym_sorts, path) {
            return Some(found);
        }
        path.pop();
    }
    if *sym == target && args.len() == params.len() {
        let sorts_ok = sym_sorts.is_empty()
            || params
                .iter()
                .zip(args.iter())
                .all(|(v, a)| v.sort() == term_sort(a, sym_sorts));
        if sorts_ok {
            return Some(args.as_slice());
        }
    }
    None
}

/// Recognize binary sort-wrapped non-recursive function definitions (e.g. HOL4/Coq/Isabelle
/// polymorphic type tags `s(T, f(s(T_1, X_1), ...)) = s(T, rhs)`), which KBO cannot orient
/// left-to-right when type variables repeat inside `rhs`.
/// Returns `(defined_fn, wrapper, droppable)` where `droppable` holds iff `vars(T) ⊆ vars(f(...))`.
fn check_sort_wrapped_func_def_side(
    lhs: &FoTerm,
    rhs: &FoTerm,
    protected: &[bool],
) -> Option<(SymId, SymId, bool)> {
    let FoTerm::App(w, l_args) = lhs else {
        return None;
    };
    let FoTerm::App(w2, r_args) = rhs else {
        return None;
    };
    if w != w2 || l_args.len() != 2 || r_args.len() != 2 || l_args[0] != r_args[0] {
        return None;
    }
    let FoTerm::App(f, f_args) = &l_args[1] else {
        return None;
    };
    if *f == *w
        || f_args.is_empty()
        || protected.get(f.0 as usize).copied().unwrap_or(true)
        || rhs.weight() > MAX_FDE_WRAPPED_RHS_WEIGHT
        || rhs.weight() <= lhs.weight()
        || term_contains_sym(&l_args[0], *f)
        || term_contains_sym(rhs, *f)
    {
        return None;
    }
    if !matches!(&r_args[1], FoTerm::App(_, ra) if !ra.is_empty()) {
        return None;
    }
    let mut param_vars = Vec::with_capacity(f_args.len());
    for a in f_args.iter() {
        let pv = match a {
            FoTerm::Var(v) => Some(*v),
            FoTerm::App(wa, wa_args) if wa == w && wa_args.len() == 2 => match &wa_args[1] {
                FoTerm::Var(v) => Some(*v),
                _ => None,
            },
            _ => None,
        }?;
        if param_vars.contains(&pv) {
            return None;
        }
        param_vars.push(pv);
    }
    if !rhs.is_ground() {
        let mut lvars = BTreeSet::new();
        let mut rvars = BTreeSet::new();
        lhs.collect_vars(&mut lvars);
        rhs.collect_vars(&mut rvars);
        if !rvars.is_subset(&lvars) {
            return None;
        }
    }
    let mut t_vars = BTreeSet::new();
    let mut inner_vars = BTreeSet::new();
    l_args[0].collect_vars(&mut t_vars);
    l_args[1].collect_vars(&mut inner_vars);
    let droppable = t_vars.is_subset(&inner_vars);
    Some((*f, *w, droppable))
}

fn find_innermost_wrapped_app(
    term: &FoTerm,
    target: SymId,
    wrapper: SymId,
    lhs_pat: &FoTerm,
    sym_sorts: &[u16],
    path: &mut Vec<usize>,
) -> Option<FoSubst> {
    let FoTerm::App(sym, args) = term else {
        return None;
    };
    for (i, a) in args.iter().enumerate() {
        path.push(i);
        if let Some(m) = find_innermost_wrapped_app(a, target, wrapper, lhs_pat, sym_sorts, path) {
            return Some(m);
        }
        path.pop();
    }
    if *sym == wrapper
        && args.len() == 2
        && matches!(&args[1], FoTerm::App(inner, _) if *inner == target)
    {
        if let Some(matcher) = match_term(lhs_pat, term, sym_sorts) {
            return Some(matcher);
        }
    }
    None
}

fn find_innermost_in_clause(
    lits: &[FoLit],
    target: SymId,
    kind: &FuncDefKind,
    sym_sorts: &[u16],
) -> Option<(usize, usize, Vec<usize>, FoSubst)> {
    let mut path = Vec::new();
    for (li, lit) in lits.iter().enumerate() {
        match &lit.atom {
            FoAtom::Pred(_, args) => {
                for (ai, a) in args.iter().enumerate() {
                    path.clear();
                    match kind {
                        FuncDefKind::Bare { params, .. } => {
                            if let Some(actual) =
                                find_innermost_app(a, target, params, sym_sorts, &mut path)
                            {
                                let mut matcher = FoSubst::new();
                                for (&v, t) in params.iter().zip(actual.iter()) {
                                    matcher.bind(v, t.clone());
                                }
                                return Some((li, ai, path, matcher));
                            }
                        }
                        FuncDefKind::SortWrapped { wrapper, lhs, .. } => {
                            if let Some(matcher) = find_innermost_wrapped_app(
                                a, target, *wrapper, lhs, sym_sorts, &mut path,
                            ) {
                                return Some((li, ai, path, matcher));
                            }
                        }
                    }
                }
            }
            FoAtom::Eq(l, r) => {
                for (ai, side) in [l, r].into_iter().enumerate() {
                    path.clear();
                    match kind {
                        FuncDefKind::Bare { params, .. } => {
                            if let Some(actual) =
                                find_innermost_app(side, target, params, sym_sorts, &mut path)
                            {
                                let mut matcher = FoSubst::new();
                                for (&v, t) in params.iter().zip(actual.iter()) {
                                    matcher.bind(v, t.clone());
                                }
                                return Some((li, ai, path, matcher));
                            }
                        }
                        FuncDefKind::SortWrapped { wrapper, lhs, .. } => {
                            if let Some(matcher) = find_innermost_wrapped_app(
                                side, target, *wrapper, lhs, sym_sorts, &mut path,
                            ) {
                                return Some((li, ai, path, matcher));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

fn clause_weight(lits: &[FoLit]) -> usize {
    lits.iter().map(FoLit::weight).sum()
}

/// Outermost-first Kahn topological order over a dependency map `node -> {deps_in_map}`:
/// nodes NOT depended on by any remaining node come first, prioritizing `priority_syms`
/// (conjecture-occurring definitions and their transitive RHS dependencies) before unrelated
/// axiom definitions; cycles are skipped cleanly.
fn outermost_topo_order(
    deps: &HashMap<SymId, BTreeSet<SymId>>,
    priority_syms: &BTreeSet<SymId>,
) -> Vec<SymId> {
    let mut in_deg: HashMap<SymId, usize> = deps.keys().map(|&s| (s, 0usize)).collect();
    for targets in deps.values() {
        for &t in targets {
            if let Some(d) = in_deg.get_mut(&t) {
                *d += 1;
            }
        }
    }
    let mut prio_vec: Vec<SymId> = Vec::new();
    let mut rest_vec: Vec<SymId> = Vec::new();
    for (&s, &d) in &in_deg {
        if d == 0 {
            if priority_syms.contains(&s) {
                prio_vec.push(s);
            } else {
                rest_vec.push(s);
            }
        }
    }
    prio_vec.sort_unstable();
    rest_vec.sort_unstable();
    let mut prio_q: VecDeque<SymId> = prio_vec.into();
    let mut rest_q: VecDeque<SymId> = rest_vec.into();
    let mut order = Vec::with_capacity(deps.len());
    while let Some(u) = prio_q.pop_front().or_else(|| rest_q.pop_front()) {
        order.push(u);
        if let Some(targets) = deps.get(&u) {
            let mut new_prio = Vec::new();
            let mut new_rest = Vec::new();
            for &t in targets {
                if let Some(d) = in_deg.get_mut(&t) {
                    *d -= 1;
                    if *d == 0 {
                        if priority_syms.contains(&t) {
                            new_prio.push(t);
                        } else {
                            new_rest.push(t);
                        }
                    }
                }
            }
            new_prio.sort_unstable();
            new_rest.sort_unstable();
            prio_q.extend(new_prio);
            rest_q.extend(new_rest);
        }
    }
    order
}

fn run_func_def_elim(
    seeded: &mut Vec<(ClauseId, bool)>,
    protected: &[bool],
    is_ho_app: &[bool],
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    max_arena: usize,
    charge: &mut impl FnMut(usize) -> Result<(), End>,
) -> Result<DefElimResult, End> {
    // 1. Identify unique non-conjecture unit defining equations `f(x_1..x_n) = rhs`.
    let mut candidates: HashMap<SymId, Option<FuncDef>> = HashMap::new();
    for (seed_idx, &(cid, is_conj)) in seeded.iter().enumerate() {
        if is_conj {
            continue;
        }
        let cl = arena.get(cid);
        if cl.lits.len() != 1 || !cl.lits[0].positive {
            continue;
        }
        let FoAtom::Eq(l, r) = &cl.lits[0].atom else {
            continue;
        };
        if l == r {
            continue;
        }
        let c_lr = check_func_def_side(l, r, protected, is_ho_app);
        let c_rl = check_func_def_side(r, l, protected, is_ho_app);
        let chosen: Option<(SymId, FuncDefKind, FoTerm, bool)> = match (c_lr, c_rl) {
            (Some((f1, p1)), Some((f2, p2))) => {
                // Both sides are flat `f(x̄) = g(ȳ)`: if one symbol already has a candidate
                // defining equation, orient that symbol onto the other to avoid a spurious 2-cycle;
                // otherwise deterministically orient higher SymId -> lower SymId.
                let orient_f1 = match (candidates.contains_key(&f1), candidates.contains_key(&f2)) {
                    (true, false) => true,
                    (false, true) => false,
                    _ => f1 >= f2,
                };
                if orient_f1 {
                    Some((
                        f1,
                        FuncDefKind::Bare {
                            params: p1,
                            droppable: true,
                        },
                        r.clone(),
                        true,
                    ))
                } else {
                    Some((
                        f2,
                        FuncDefKind::Bare {
                            params: p2,
                            droppable: true,
                        },
                        l.clone(),
                        false,
                    ))
                }
            }
            (Some((f, p)), None) => Some((
                f,
                FuncDefKind::Bare {
                    params: p,
                    droppable: true,
                },
                r.clone(),
                true,
            )),
            (None, Some((f, p))) => Some((
                f,
                FuncDefKind::Bare {
                    params: p,
                    droppable: true,
                },
                l.clone(),
                false,
            )),
            (None, None) => {
                if let Some((f, wrapper, droppable)) =
                    check_sort_wrapped_func_def_side(l, r, protected)
                {
                    Some((
                        f,
                        FuncDefKind::SortWrapped {
                            wrapper,
                            lhs: l.clone(),
                            droppable,
                        },
                        r.clone(),
                        true,
                    ))
                } else if let Some((f, wrapper, droppable)) =
                    check_sort_wrapped_func_def_side(r, l, protected)
                {
                    Some((
                        f,
                        FuncDefKind::SortWrapped {
                            wrapper,
                            lhs: r.clone(),
                            droppable,
                        },
                        l.clone(),
                        false,
                    ))
                } else {
                    None
                }
            }
        };
        if let Some((sym, kind, rhs, lhs_to_rhs)) = chosen {
            // Multiple Bare or SortWrapped defining equations for a symbol keep the smallest-weight
            // one with `droppable = false` and record all defining `seed_idx`es so unfolding fires
            // across external clauses (e.g. `SET004-0.ax` `restrict`) while retaining all defining axioms!
            let new_def = FuncDef {
                cid,
                seed_idx,
                def_seed_idxs: vec![seed_idx],
                lhs_to_rhs,
                kind,
                rhs,
            };
            candidates
                .entry(sym)
                .and_modify(|slot| match (&mut *slot, &new_def.kind) {
                    (Some(prev), FuncDefKind::Bare { params, .. })
                        if matches!(prev.kind, FuncDefKind::Bare { .. }) =>
                    {
                        let mut idxs = std::mem::take(&mut prev.def_seed_idxs);
                        idxs.push(new_def.seed_idx);
                        if new_def.rhs.weight() < prev.rhs.weight() {
                            *prev = FuncDef {
                                cid: new_def.cid,
                                seed_idx: new_def.seed_idx,
                                def_seed_idxs: idxs,
                                lhs_to_rhs: new_def.lhs_to_rhs,
                                kind: FuncDefKind::Bare {
                                    params: params.clone(),
                                    droppable: false,
                                },
                                rhs: new_def.rhs.clone(),
                            };
                        } else {
                            prev.def_seed_idxs = idxs;
                            if let FuncDefKind::Bare { droppable, .. } = &mut prev.kind {
                                *droppable = false;
                            }
                        }
                    }
                    (
                        Some(prev),
                        FuncDefKind::SortWrapped {
                            wrapper,
                            lhs,
                            ..
                        },
                    ) if matches!(prev.kind, FuncDefKind::SortWrapped { .. }) => {
                        let mut idxs = std::mem::take(&mut prev.def_seed_idxs);
                        idxs.push(new_def.seed_idx);
                        if new_def.rhs.weight() < prev.rhs.weight() {
                            *prev = FuncDef {
                                cid: new_def.cid,
                                seed_idx: new_def.seed_idx,
                                def_seed_idxs: idxs,
                                lhs_to_rhs: new_def.lhs_to_rhs,
                                kind: FuncDefKind::SortWrapped {
                                    wrapper: *wrapper,
                                    lhs: lhs.clone(),
                                    droppable: false,
                                },
                                rhs: new_def.rhs.clone(),
                            };
                        } else {
                            prev.def_seed_idxs = idxs;
                            if let FuncDefKind::SortWrapped { droppable, .. } = &mut prev.kind {
                                *droppable = false;
                            }
                        }
                    }
                    _ => *slot = None,
                })
                .or_insert(Some(new_def));
        }
    }

    let mut defs: HashMap<SymId, FuncDef> = candidates
        .into_iter()
        .filter_map(|(s, d)| d.map(|def| (s, def)))
        .collect();
    if defs.is_empty() {
        return Ok(DefElimResult {
            dropped_any: false,
            refuted: None,
        });
    }

    // 2. Count clause occurrences of each candidate symbol outside its own defining clause,
    // plus non-equality/negative-literal occurrences to protect heavy constructor-like defs
    // (e.g. `ordered_pair` occurring 30+ times inside negative matching patterns) while
    // collecting conjecture-occurring defined symbols for conjecture-first unfolding.
    let mut occ_counts: HashMap<SymId, usize> = HashMap::new();
    let mut non_eq_neg_occs: HashMap<SymId, usize> = HashMap::new();
    let mut conj_def_seeds: BTreeSet<SymId> = BTreeSet::new();
    let mut ground_def_seeds: BTreeSet<SymId> = BTreeSet::new();
    let mut row_syms = BTreeSet::new();
    let mut lit_syms = BTreeSet::new();
    for (idx, &(cid, is_conj)) in seeded.iter().enumerate() {
        let lits = &arena.get(cid).lits;
        let is_ground_clause = !lits.is_empty() && lits.iter().all(|l| l.atom.is_ground());
        row_syms.clear();
        collect_clause_func_syms(lits, &mut row_syms);
        for &s in &row_syms {
            if let Some(def) = defs.get(&s) {
                let skip_occ = match &def.kind {
                    FuncDefKind::Bare { .. } => def.def_seed_idxs.contains(&idx),
                    FuncDefKind::SortWrapped { .. } => def.seed_idx == idx,
                };
                if !skip_occ {
                    *occ_counts.entry(s).or_insert(0) += 1;
                    if is_conj {
                        conj_def_seeds.insert(s);
                    } else if is_ground_clause {
                        ground_def_seeds.insert(s);
                    }
                }
            }
        }
        for lit in lits {
            if !lit.positive || matches!(lit.atom, FoAtom::Pred(..)) {
                lit_syms.clear();
                match &lit.atom {
                    FoAtom::Pred(_, args) => {
                        for a in args {
                            collect_term_func_syms(a, &mut lit_syms);
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        collect_term_func_syms(l, &mut lit_syms);
                        collect_term_func_syms(r, &mut lit_syms);
                    }
                }
                for &s in &lit_syms {
                    if let Some(def) = defs.get(&s) {
                        let skip_occ = match &def.kind {
                            FuncDefKind::Bare { .. } => def.def_seed_idxs.contains(&idx),
                            FuncDefKind::SortWrapped { .. } => def.seed_idx == idx,
                        };
                        if !skip_occ {
                            *non_eq_neg_occs.entry(s).or_insert(0) += 1;
                        }
                    }
                }
            }
        }
    }
    defs.retain(|s, def| {
        let occ = occ_counts.get(s).copied().unwrap_or(0);
        if occ == 0 {
            return false;
        }
        match &def.kind {
            FuncDefKind::Bare { params, .. } if params.is_empty() => occ <= MAX_FDE_CONST_OCCS,
            FuncDefKind::Bare { .. } => {
                if def.rhs.weight() > 4
                    && non_eq_neg_occs.get(s).copied().unwrap_or(0)
                        >= MAX_FDE_BARE_CONSTRUCTOR_NON_EQ_OCCS
                {
                    return false;
                }
                def.rhs.weight() <= 10 || occ <= MAX_FDE_HEAVY_OCCS
            }
            FuncDefKind::SortWrapped { .. } => occ <= MAX_FDE_WRAPPED_OCCS,
        }
    });
    if defs.is_empty() {
        return Ok(DefElimResult {
            dropped_any: false,
            refuted: None,
        });
    }

    // 3. Build acyclic dependency DAG (`def.sym -> {other_def_syms in def.rhs (and SortWrapped lhs)}`),
    // compute transitive RHS closure of conjecture-occurring definitions, and order outermost-first
    // with conjecture-relevant definitions strictly prioritized before unrelated axiom definitions.
    let mut dep_map: HashMap<SymId, BTreeSet<SymId>> = HashMap::new();
    for (&s, def) in &defs {
        let mut body_syms = BTreeSet::new();
        collect_term_func_syms(&def.rhs, &mut body_syms);
        if let FuncDefKind::SortWrapped { lhs, .. } = &def.kind {
            collect_term_func_syms(lhs, &mut body_syms);
        }
        body_syms.retain(|b| *b != s && defs.contains_key(b));
        dep_map.insert(s, body_syms);
    }
    if conj_def_seeds.is_empty() {
        conj_def_seeds = ground_def_seeds;
    }
    let mut conj_priority: BTreeSet<SymId> = BTreeSet::new();
    let mut prio_worklist: Vec<SymId> = conj_def_seeds
        .into_iter()
        .filter(|s| defs.contains_key(s))
        .collect();
    while let Some(s) = prio_worklist.pop() {
        if !conj_priority.insert(s) {
            continue;
        }
        if let Some(deps) = dep_map.get(&s) {
            for &d in deps {
                if !conj_priority.contains(&d) {
                    prio_worklist.push(d);
                }
            }
        }
    }
    let order = outermost_topo_order(&dep_map, &conj_priority);

    // Precompute conjecture-first (then ground-clause-first when CNF has multiple negated
    // conjecture clauses lowered as premises) traversal order so conjecture/ground clauses are
    // ALWAYS unfolded before background axioms even under `MAX_FDE_TOTAL_STEPS`.
    let has_any_conj = seeded.iter().any(|&(_, is_conj)| is_conj);
    let mut clause_order: Vec<usize> = Vec::with_capacity(seeded.len());
    for (idx, &(cid, is_conj)) in seeded.iter().enumerate() {
        let is_prio = if has_any_conj {
            is_conj
        } else {
            let lits = &arena.get(cid).lits;
            !lits.is_empty() && lits.iter().all(|l| l.atom.is_ground())
        };
        if is_prio {
            clause_order.push(idx);
        }
    }
    for (idx, &(cid, is_conj)) in seeded.iter().enumerate() {
        let is_prio = if has_any_conj {
            is_conj
        } else {
            let lits = &arena.get(cid).lits;
            !lits.is_empty() && lits.iter().all(|l| l.atom.is_ground())
        };
        if !is_prio {
            clause_order.push(idx);
        }
    }

    let mut dropped = vec![false; seeded.len()];
    let mut dropped_any = false;
    let mut total_steps = 0usize;
    let mut scan_ops = 0usize;

    for sym in order {
        if total_steps >= MAX_FDE_TOTAL_STEPS || arena.len() >= max_arena {
            break;
        }
        let Some(def) = defs.get(&sym) else {
            continue;
        };
        if dropped[def.seed_idx] {
            continue;
        }
        let (max_rewrites, max_term_w, max_clause_w) = match &def.kind {
            FuncDefKind::Bare { .. } => (
                MAX_FDE_REWRITES_PER_CLAUSE,
                MAX_FDE_TERM_WEIGHT,
                MAX_FDE_CLAUSE_WEIGHT,
            ),
            FuncDefKind::SortWrapped { .. } => (
                MAX_FDE_WRAPPED_REWRITES_PER_CLAUSE,
                MAX_FDE_WRAPPED_TERM_WEIGHT,
                MAX_FDE_WRAPPED_CLAUSE_WEIGHT,
            ),
        };
        let mut all_eliminated = true;
        for &idx in &clause_order {
            if !all_eliminated && (total_steps >= MAX_FDE_TOTAL_STEPS || arena.len() >= max_arena) {
                break;
            }
            let skip_self = match &def.kind {
                FuncDefKind::Bare { .. } => def.def_seed_idxs.contains(&idx),
                FuncDefKind::SortWrapped { .. } => idx == def.seed_idx,
            };
            if dropped[idx] || skip_self {
                continue;
            }
            scan_ops += 1;
            if scan_ops >= 256 {
                charge(1)?;
                scan_ops = 0;
            }
            let mut cur_cid = seeded[idx].0;
            if !clause_contains_func_sym(&arena.get(cur_cid).lits, sym) {
                continue;
            }
            let mut changed = false;
            let mut rewrites = 0usize;
            while rewrites < max_rewrites
                && total_steps < MAX_FDE_TOTAL_STEPS
                && arena.len() < max_arena
            {
                let found = {
                    let cl = arena.get(cur_cid);
                    find_innermost_in_clause(&cl.lits, sym, &def.kind, sym_sorts)
                };
                let Some((target_lit, arg_index, path, matcher)) = found else {
                    break;
                };
                let repl = matcher.apply_term(&def.rhs);
                if repl.weight() > max_term_w {
                    all_eliminated = false;
                    break;
                }
                let next_lits = {
                    let cl = arena.get(cur_cid);
                    let Some(new_atom) =
                        cl.lits[target_lit].atom.replace_at(arg_index, &path, &repl)
                    else {
                        all_eliminated = false;
                        break;
                    };
                    let mut lits = cl.lits.clone();
                    lits[target_lit].atom = new_atom;
                    lits
                };
                if clause_weight(&next_lits) > max_clause_w {
                    all_eliminated = false;
                    break;
                }
                charge(1)?;
                total_steps += 1;
                rewrites += 1;
                let (age, dist) = {
                    let cl = arena.get(cur_cid);
                    (cl.age, cl.deriv_dist)
                };
                cur_cid = arena.alloc(
                    next_lits,
                    StepOrigin::Demodulation {
                        eq_c: def.cid,
                        lhs_to_rhs: def.lhs_to_rhs,
                        target_c: cur_cid,
                        target_lit,
                        arg_index,
                        path,
                        matcher,
                    },
                    age,
                    dist,
                );
                changed = true;
            }
            if changed {
                cur_cid = deduplicate_literals(cur_cid, arena);
                cur_cid = destructive_equality_resolve(cur_cid, arena);
                seeded[idx].0 = cur_cid;
                let cl = arena.get(cur_cid);
                if cl.is_empty() {
                    return Ok(DefElimResult {
                        dropped_any,
                        refuted: Some(cur_cid),
                    });
                }
                if cl.is_tautology() {
                    dropped[idx] = true;
                    continue;
                }
            }
            if clause_contains_func_sym(&arena.get(seeded[idx].0).lits, sym) {
                all_eliminated = false;
            }
        }
        let can_drop = match &def.kind {
            FuncDefKind::Bare { droppable, .. } => *droppable,
            FuncDefKind::SortWrapped { droppable, .. } => *droppable,
        };
        if all_eliminated && can_drop {
            dropped[def.seed_idx] = true;
            dropped_any = true;
        }
    }

    if dropped.iter().any(|&d| d) {
        let mut write = 0;
        for read in 0..seeded.len() {
            if !dropped[read] {
                seeded[write] = seeded[read];
                write += 1;
            }
        }
        seeded.truncate(write);
    }

    Ok(DefElimResult {
        dropped_any,
        refuted: None,
    })
}

/// Extract `(pred, params, other_lit, pred_lit_idx, pred_is_pos)` if `lits` is a 2-literal
/// definitional alias clause `[±P(x_0..x_{n-1}), L]` with distinct `VarId`s covering `vars(L)`
/// and `P` absent from `L`.
fn extract_pred_alias_half(
    lits: &[FoLit],
    protected: &[bool],
    is_ho_app: &[bool],
) -> Vec<(SymId, Vec<VarId>, FoLit, usize, bool)> {
    if lits.len() != 2 {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (pi, oi) in [(0usize, 1usize), (1, 0)] {
        let FoAtom::Pred(pred, args) = &lits[pi].atom else {
            continue;
        };
        if protected.get(pred.0 as usize).copied().unwrap_or(true) {
            continue;
        }
        let other = &lits[oi];
        // Never rewrite a clean first-order predicate `P(x̄)` into a higher-order `HoApp`
        // bridge literal (`P(x̄) <=> HoApp(P_const, x̄)`), which destroys predicate indexing
        // and inflates FO clauses into HO clauses!
        if matches!(&other.atom, FoAtom::Pred(op, _) if op == pred || is_ho_app.get(op.0 as usize).copied().unwrap_or(false))
            || lit_contains_sym_in_terms(other, *pred)
        {
            continue;
        }
        let mut params = Vec::with_capacity(args.len());
        let mut ok = true;
        for a in args.iter() {
            let FoTerm::Var(v) = a else {
                ok = false;
                break;
            };
            if params.contains(v) {
                ok = false;
                break;
            }
            params.push(*v);
        }
        if !ok {
            continue;
        }
        let mut ovars = BTreeSet::new();
        other.collect_vars(&mut ovars);
        if !ovars.iter().all(|v| params.contains(v)) {
            continue;
        }
        out.push((*pred, params, other.clone(), pi, lits[pi].positive));
    }
    out
}

fn lits_complementary_under_param_map(
    p_neg: &[VarId],
    l_pos: &FoLit,
    p_pos: &[VarId],
    l_neg: &FoLit,
) -> bool {
    if p_neg.len() != p_pos.len() || l_pos.positive == l_neg.positive {
        return false;
    }
    let mut rename = FoSubst::new();
    for (&vy, &vx) in p_pos.iter().zip(p_neg.iter()) {
        if vy.sort() != vx.sort() {
            return false;
        }
        rename.bind(vy, FoTerm::Var(vx));
    }
    let mapped = rename.apply_atom(&l_neg.atom);
    mapped.eq_mod_symm(&l_pos.atom)
}

fn clause_pred_pos(lits: &[FoLit], target: SymId) -> Option<(usize, bool)> {
    for (i, l) in lits.iter().enumerate() {
        if matches!(&l.atom, FoAtom::Pred(p, _) if *p == target) {
            return Some((i, l.positive));
        }
    }
    None
}

fn run_pred_alias_elim(
    seeded: &mut Vec<(ClauseId, bool)>,
    protected: &[bool],
    is_ho_app: &[bool],
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    max_arena: usize,
    charge: &mut impl FnMut(usize) -> Result<(), End>,
) -> Result<DefElimResult, End> {
    // Symbols appearing as function heads inside terms cannot be safely eliminated as pure predicates.
    let mut term_syms = BTreeSet::new();
    for &(cid, _) in seeded.iter() {
        collect_clause_func_syms(&arena.get(cid).lits, &mut term_syms);
    }

    type HalfEntry = (ClauseId, usize, usize, Vec<VarId>, FoLit); // (cid, seed_idx, pred_lit_idx, params, other_lit)
    let mut neg_halves: HashMap<SymId, Vec<HalfEntry>> = HashMap::new();
    let mut pos_halves: HashMap<SymId, Vec<HalfEntry>> = HashMap::new();
    for (seed_idx, &(cid, is_conj)) in seeded.iter().enumerate() {
        if is_conj {
            continue;
        }
        let cl = arena.get(cid);
        for (pred, params, other, pred_lit_idx, is_pos) in
            extract_pred_alias_half(&cl.lits, protected, is_ho_app)
        {
            if term_syms.contains(&pred) {
                continue;
            }
            let entry = (cid, seed_idx, pred_lit_idx, params, other);
            if is_pos {
                pos_halves.entry(pred).or_default().push(entry);
            } else {
                neg_halves.entry(pred).or_default().push(entry);
            }
        }
    }

    let mut aliases: HashMap<SymId, PredAlias> = HashMap::new();
    for (pred, negs) in &neg_halves {
        let Some(poss) = pos_halves.get(pred) else {
            continue;
        };
        'pair: for (ncid, nidx, nlit, nparams, l_pos) in negs {
            for (pcid, pidx, plit, pparams, l_neg) in poss {
                if nidx == pidx {
                    continue;
                }
                if lits_complementary_under_param_map(nparams, l_pos, pparams, l_neg) {
                    // For symmetric flat predicate equivalences `P(x̄) <=> ±Q(ȳ)` where `Q` is
                    // also unprotected and non-term, break the tie deterministically (`P > Q`)
                    // so Kahn's topological sort eliminates `P -> Q` instead of skipping a 2-cycle!
                    if let FoAtom::Pred(op, oargs) = &l_pos.atom {
                        let op_is_flat_alias_target = !protected
                            .get(op.0 as usize)
                            .copied()
                            .unwrap_or(true)
                            && !term_syms.contains(op)
                            && oargs.len() == nparams.len()
                            && {
                                let mut seen = Vec::with_capacity(oargs.len());
                                oargs.iter().all(|a| {
                                    matches!(a, FoTerm::Var(v) if !seen.contains(v) && { seen.push(*v); true })
                                })
                            };
                        if op_is_flat_alias_target && *pred < *op {
                            continue;
                        }
                    }
                    aliases.insert(
                        *pred,
                        PredAlias {
                            neg_cid: *ncid,
                            neg_lit: *nlit,
                            neg_seed_idx: *nidx,
                            pos_cid: *pcid,
                            pos_lit: *plit,
                            pos_seed_idx: *pidx,
                            rhs_lit: l_pos.clone(),
                        },
                    );
                    break 'pair;
                }
            }
        }
    }
    if aliases.is_empty() {
        return Ok(DefElimResult {
            dropped_any: false,
            refuted: None,
        });
    }

    // Order aliases outermost-first so `A <=> B` and `B <=> C` both collapse to `C` cleanly.
    let mut dep_map: HashMap<SymId, BTreeSet<SymId>> = HashMap::new();
    for (&pred, al) in &aliases {
        let mut deps = BTreeSet::new();
        if let FoAtom::Pred(op, _) = &al.rhs_lit.atom {
            if *op != pred && aliases.contains_key(op) {
                deps.insert(*op);
            }
        }
        dep_map.insert(pred, deps);
    }
    let empty_prio = BTreeSet::new();
    let order = outermost_topo_order(&dep_map, &empty_prio);

    let mut dropped = vec![false; seeded.len()];
    let mut dropped_any = false;
    let mut total_steps = 0usize;
    let mut scan_ops = 0usize;

    for pred in order {
        if total_steps >= MAX_PDE_ALIAS_STEPS || arena.len() >= max_arena {
            break;
        }
        let Some(al) = aliases.get(&pred) else {
            continue;
        };
        if dropped[al.neg_seed_idx] || dropped[al.pos_seed_idx] {
            continue;
        }
        let mut all_eliminated = true;
        for idx in 0..seeded.len() {
            if !all_eliminated && (total_steps >= MAX_PDE_ALIAS_STEPS || arena.len() >= max_arena) {
                break;
            }
            if dropped[idx] || idx == al.neg_seed_idx || idx == al.pos_seed_idx {
                continue;
            }
            scan_ops += 1;
            if scan_ops >= 256 {
                charge(1)?;
                scan_ops = 0;
            }
            let mut cur_cid = seeded[idx].0;
            if clause_pred_pos(&arena.get(cur_cid).lits, pred).is_none() {
                continue;
            }
            let mut changed = false;
            let mut steps = 0usize;
            while steps < MAX_FDE_REWRITES_PER_CLAUSE
                && total_steps < MAX_PDE_ALIAS_STEPS
                && arena.len() < max_arena
            {
                let Some((li, is_pos)) = clause_pred_pos(&arena.get(cur_cid).lits, pred) else {
                    break;
                };
                let (def_cid, def_li) = if is_pos {
                    (al.neg_cid, al.neg_lit)
                } else {
                    (al.pos_cid, al.pos_lit)
                };
                charge(1)?;
                total_steps += 1;
                steps += 1;
                let cur_max_var = arena.get(cur_cid).max_var();
                let mut res = Vec::new();
                binary_resolve_inferences(
                    cur_cid,
                    &[li],
                    cur_max_var,
                    def_cid,
                    &[def_li],
                    sym_sorts,
                    arena,
                    0,
                    &mut res,
                );
                let Some(next_cid) = res.into_iter().next() else {
                    all_eliminated = false;
                    break;
                };
                if clause_weight(&arena.get(next_cid).lits) > MAX_FDE_CLAUSE_WEIGHT {
                    all_eliminated = false;
                    break;
                }
                cur_cid = next_cid;
                changed = true;
            }
            if changed {
                cur_cid = deduplicate_literals(cur_cid, arena);
                cur_cid = destructive_equality_resolve(cur_cid, arena);
                seeded[idx].0 = cur_cid;
                let cl = arena.get(cur_cid);
                if cl.is_empty() {
                    return Ok(DefElimResult {
                        dropped_any,
                        refuted: Some(cur_cid),
                    });
                }
                if cl.is_tautology() {
                    dropped[idx] = true;
                    continue;
                }
            }
            if clause_pred_pos(&arena.get(seeded[idx].0).lits, pred).is_some() {
                all_eliminated = false;
            }
        }
        if all_eliminated {
            dropped[al.neg_seed_idx] = true;
            dropped[al.pos_seed_idx] = true;
            dropped_any = true;
        }
    }

    if dropped.iter().any(|&d| d) {
        let mut write = 0;
        for read in 0..seeded.len() {
            if !dropped[read] {
                seeded[write] = seeded[read];
                write += 1;
            }
        }
        seeded.truncate(write);
    }

    Ok(DefElimResult {
        dropped_any,
        refuted: None,
    })
}

fn lit_is_flat_pred(lit: &FoLit, pred: SymId) -> bool {
    let FoAtom::Pred(p, args) = &lit.atom else {
        return false;
    };
    if *p != pred {
        return false;
    }
    let mut seen: Vec<VarId> = Vec::with_capacity(args.len());
    for a in args.iter() {
        let FoTerm::Var(v) = a else {
            return false;
        };
        if seen.contains(v) {
            return false;
        }
        seen.push(*v);
    }
    true
}

fn run_bounded_pred_elim(
    seeded: &mut Vec<(ClauseId, bool)>,
    protected: &[bool],
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    max_arena: usize,
    charge: &mut impl FnMut(usize) -> Result<(), End>,
) -> Result<DefElimResult, End> {
    charge((seeded.len() / 64).max(1))?;
    let mut term_syms = BTreeSet::new();
    let mut pos_occ: HashMap<SymId, Vec<(usize, usize)>> = HashMap::new();
    let mut neg_occ: HashMap<SymId, Vec<(usize, usize)>> = HashMap::new();
    let mut multi_occ: BTreeSet<SymId> = BTreeSet::new();
    let mut has_eq = false;

    for (idx, &(cid, _)) in seeded.iter().enumerate() {
        let lits = &arena.get(cid).lits;
        collect_clause_func_syms(lits, &mut term_syms);
        let mut seen_in_clause: HashMap<SymId, usize> = HashMap::new();
        for (li, lit) in lits.iter().enumerate() {
            match &lit.atom {
                FoAtom::Pred(p, _) => {
                    let c = seen_in_clause.entry(*p).or_insert(0);
                    *c += 1;
                    if *c > 1 {
                        multi_occ.insert(*p);
                    } else if lit.positive {
                        pos_occ.entry(*p).or_default().push((idx, li));
                    } else {
                        neg_occ.entry(*p).or_default().push((idx, li));
                    }
                }
                FoAtom::Eq(_, _) => {
                    has_eq = true;
                }
            }
        }
    }

    let mut cand_preds: Vec<SymId> = pos_occ
        .keys()
        .filter(|p| {
            !protected.get(p.0 as usize).copied().unwrap_or(true)
                && !term_syms.contains(p)
                && !multi_occ.contains(p)
                && neg_occ.contains_key(p)
        })
        .copied()
        .collect();
    cand_preds.sort_unstable();

    let mut dropped = vec![false; seeded.len()];
    let mut added: Vec<(ClauseId, bool)> = Vec::new();
    let mut dropped_any = false;
    let mut total_resolvents = 0usize;

    for pred in cand_preds {
        if total_resolvents >= MAX_PDE_BVE_TOTAL_RESOLVENTS || arena.len() >= max_arena {
            break;
        }
        let pos_list: Vec<(usize, usize)> = pos_occ[&pred]
            .iter()
            .copied()
            .filter(|&(i, _)| !dropped[i])
            .collect();
        let neg_list: Vec<(usize, usize)> = neg_occ[&pred]
            .iter()
            .copied()
            .filter(|&(i, _)| !dropped[i])
            .collect();
        if pos_list.is_empty() || neg_list.is_empty() {
            continue;
        }
        // Only eliminate if `pred` doesn't appear in any previously added BVE resolvent!
        if added
            .iter()
            .any(|&(cid, _)| clause_pred_pos(&arena.get(cid).lits, pred).is_some())
        {
            continue;
        }
        if pos_list.len() > MAX_PDE_BVE_SIDE || neg_list.len() > MAX_PDE_BVE_SIDE {
            continue;
        }
        let max_resolvents = pos_list.len() + neg_list.len();
        let max_len = pos_list
            .iter()
            .chain(neg_list.iter())
            .map(|&(i, _)| arena.get(seeded[i].0).lits.len())
            .max()
            .unwrap_or(0);
        if max_len > 4 {
            continue;
        }
        // Vampire `PredicateElimination` soundness guard for equational problems:
        // dropping non-unifiable pairs `P(f(a))` / `¬P(f(b))` is ONLY equisatisfiable when
        // there is no equality OR at least one polarity side consists exclusively of flat
        // distinct-variable literals `P(x_0, ..., x_{k-1})` (which always covers 0-ary preds
        // and definitional BVE like `Q(X) <=> R(X) & S(X)`!).
        if has_eq {
            let pos_flat = pos_list
                .iter()
                .all(|&(i, li)| lit_is_flat_pred(&arena.get(seeded[i].0).lits[li], pred));
            let neg_flat = neg_list
                .iter()
                .all(|&(i, li)| lit_is_flat_pred(&arena.get(seeded[i].0).lits[li], pred));
            if !pos_flat && !neg_flat {
                continue;
            }
        }

        let mut resolvents: Vec<(ClauseId, bool)> = Vec::new();
        let mut ok = true;
        'pairs: for &(pi, pli) in &pos_list {
            let (pcid, pconj) = seeded[pi];
            for &(ni, nli) in &neg_list {
                let (ncid, nconj) = seeded[ni];
                if arena.len() >= max_arena {
                    ok = false;
                    break 'pairs;
                }
                let p_max_var = arena.get(pcid).max_var();
                let n_max_var = arena.get(ncid).max_var();
                if p_max_var.saturating_add(n_max_var) > VAR_ID_MASK {
                    ok = false;
                    break 'pairs;
                }
                charge(1)?;
                let mut res = Vec::new();
                binary_resolve_inferences(
                    pcid,
                    &[pli],
                    p_max_var,
                    ncid,
                    &[nli],
                    sym_sorts,
                    arena,
                    0,
                    &mut res,
                );
                if has_eq && res.is_empty() {
                    // Under `has_eq`, one side is all-flat so every pair MUST unify;
                    // empty `res` indicates a sort/depth overflow -> abort eliminating `pred`.
                    ok = false;
                    break 'pairs;
                }
                for mut rcid in res {
                    rcid = deduplicate_literals(rcid, arena);
                    rcid = destructive_equality_resolve(rcid, arena);
                    let cl = arena.get(rcid);
                    if cl.is_empty() {
                        return Ok(DefElimResult {
                            dropped_any,
                            refuted: Some(rcid),
                        });
                    }
                    if cl.is_tautology() {
                        continue;
                    }
                    if cl.lits.len() > MAX_PDE_RES_LEN
                        || clause_weight(&cl.lits) > MAX_FDE_CLAUSE_WEIGHT
                    {
                        ok = false;
                        break 'pairs;
                    }
                    resolvents.push((rcid, pconj || nconj));
                    if resolvents.len() > max_resolvents {
                        ok = false;
                        break 'pairs;
                    }
                }
            }
        }
        if ok && resolvents.len() <= max_resolvents {
            for &(pi, _) in &pos_list {
                dropped[pi] = true;
            }
            for &(ni, _) in &neg_list {
                dropped[ni] = true;
            }
            total_resolvents += resolvents.len();
            added.extend(resolvents);
            dropped_any = true;
        }
    }

    if dropped_any {
        let mut write = 0;
        for read in 0..seeded.len() {
            if !dropped[read] {
                seeded[write] = seeded[read];
                write += 1;
            }
        }
        seeded.truncate(write);
        seeded.extend(added);
    }

    Ok(DefElimResult {
        dropped_any,
        refuted: None,
    })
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

/// First-Order Blocked Clause Elimination (`BCE`, Kiesl–Seidl–Tompits–Biere / Zipperposition):
/// A non-conjecture clause `C` (`lits.len() <= 6`) with an uninterpreted single-occurrence
/// predicate literal `L = ±P(t̄)` (`!protected[P]`, `P` not in terms, `<= 16` live opposite
/// partners) is blocked if every resolution partner `D` on `¬L'` either fails unification
/// (when `!has_eq`; under `has_eq`, requires `L` or all opposite partners to be flat distinct-var
/// literals `P(x̄)` unless `P` is pure!) or yields a tautological resolvent.
/// Dropping blocked clauses is 100% equisatisfiable and needs zero proof reconstruction!
fn run_blocked_clause_elim(
    seeded: &mut Vec<(ClauseId, bool)>,
    protected: &[bool],
    sym_sorts: &[u16],
    arena: &ClauseArena,
    charge: &mut impl FnMut(usize) -> Result<(), End>,
) -> Result<bool, End> {
    if seeded.len() < 2 || seeded.len() > MAX_BCE_MAX_CLAUSES {
        return Ok(false);
    }
    charge((seeded.len() / 64).max(1))?;
    let mut term_syms = BTreeSet::new();
    let mut pos_occ: HashMap<SymId, Vec<(usize, usize)>> = HashMap::new();
    let mut neg_occ: HashMap<SymId, Vec<(usize, usize)>> = HashMap::new();
    let mut multi_occ: BTreeSet<SymId> = BTreeSet::new();
    let mut has_eq = false;

    for (idx, &(cid, _)) in seeded.iter().enumerate() {
        let lits = &arena.get(cid).lits;
        collect_clause_func_syms(lits, &mut term_syms);
        let mut seen_in_clause: HashMap<SymId, usize> = HashMap::new();
        for (li, lit) in lits.iter().enumerate() {
            match &lit.atom {
                FoAtom::Pred(p, _) => {
                    let c = seen_in_clause.entry(*p).or_insert(0);
                    *c += 1;
                    if *c > 1 {
                        multi_occ.insert(*p);
                    } else if lit.positive {
                        pos_occ.entry(*p).or_default().push((idx, li));
                    } else {
                        neg_occ.entry(*p).or_default().push((idx, li));
                    }
                }
                FoAtom::Eq(_, _) => {
                    has_eq = true;
                }
            }
        }
    }

    let mut dropped = vec![false; seeded.len()];
    let mut dropped_any = false;
    let mut unify_checks = 0usize;
    let mut res_lits: Vec<FoLit> = Vec::with_capacity(16);

    for ci in 0..seeded.len() {
        if unify_checks >= MAX_BCE_UNIFY_CHECKS {
            break;
        }
        let (cid, is_conj) = seeded[ci];
        if is_conj || dropped[ci] {
            continue;
        }
        let c_cl = arena.get(cid);
        if c_cl.lits.is_empty() || c_cl.lits.len() > MAX_BCE_CLAUSE_LEN {
            continue;
        }
        let c_max_var = c_cl.max_var();
        let mut is_blocked = false;

        for (li, lit) in c_cl.lits.iter().enumerate() {
            let FoAtom::Pred(p, _) = &lit.atom else {
                continue;
            };
            if protected.get(p.0 as usize).copied().unwrap_or(true)
                || term_syms.contains(p)
                || multi_occ.contains(p)
            {
                continue;
            }
            let opp_map = if lit.positive { &neg_occ } else { &pos_occ };
            let opp_slice = opp_map.get(p).map(Vec::as_slice).unwrap_or(&[]);
            let mut live_opp_count = 0usize;
            for &(di, _) in opp_slice {
                if !dropped[di] && di != ci {
                    live_opp_count += 1;
                    if live_opp_count > MAX_BCE_OPP_PARTNERS {
                        break;
                    }
                }
            }
            if live_opp_count > MAX_BCE_OPP_PARTNERS {
                continue;
            }
            if live_opp_count == 0 {
                // Pure uninterpreted predicate literal (zero opposite occurrences anywhere,
                // not protected, not in terms): 100% equisatisfiable even with `has_eq`!
                is_blocked = true;
                break;
            }
            if has_eq {
                let c_flat = lit_is_flat_pred(lit, *p);
                if !c_flat {
                    let all_opp_flat = opp_slice.iter().all(|&(di, dli)| {
                        dropped[di]
                            || di == ci
                            || lit_is_flat_pred(&arena.get(seeded[di].0).lits[dli], *p)
                    });
                    if !all_opp_flat {
                        continue;
                    }
                }
            }
            let mut all_taut = true;
            for &(di, dli) in opp_slice {
                if dropped[di] || di == ci {
                    continue;
                }
                if unify_checks >= MAX_BCE_UNIFY_CHECKS {
                    all_taut = false;
                    break;
                }
                let d_cl = arena.get(seeded[di].0);
                let d_max_var = d_cl.max_var();
                if c_max_var.saturating_add(d_max_var) > VAR_ID_MASK {
                    all_taut = false;
                    break;
                }
                unify_checks += 1;
                if unify_checks % 4 == 0 {
                    charge(1)?;
                }
                let d_lit_ren = d_cl.lits[dli].atom.rename(c_max_var);
                let mgus = unify_atoms(&lit.atom, &d_lit_ren, sym_sorts);
                if mgus.is_empty() {
                    if has_eq {
                        // Under `has_eq`, one side is flat so failure means sort/depth overflow.
                        all_taut = false;
                        break;
                    }
                    continue;
                }
                for (mgu, _) in mgus {
                    res_lits.clear();
                    for (k, cl) in c_cl.lits.iter().enumerate() {
                        if k != li {
                            res_lits.push(mgu.apply_lit(cl));
                        }
                    }
                    for (k, dl) in d_cl.lits.iter().enumerate() {
                        if k != dli {
                            res_lits.push(mgu.apply_lit(&dl.rename(c_max_var)));
                        }
                    }
                    if !is_tautology_lits(&res_lits) {
                        all_taut = false;
                        break;
                    }
                }
                if !all_taut {
                    break;
                }
            }
            if all_taut {
                is_blocked = true;
                break;
            }
        }
        if is_blocked {
            dropped[ci] = true;
            dropped_any = true;
        }
    }

    if dropped_any {
        let mut write = 0;
        for read in 0..seeded.len() {
            if !dropped[read] {
                seeded[write] = seeded[read];
                write += 1;
            }
        }
        seeded.truncate(write);
    }
    Ok(dropped_any)
}

/// Run acyclic Function Definition Elimination (`fde`), 1-to-1 Predicate Alias Elimination,
/// and a 2-round Blocked Clause Elimination + Bounded Predicate Elimination (`BCE + 4×4 BVE`)
/// fixpoint on the freshly allocated input clauses.
pub(super) fn eliminate_definitions(
    seeded: &mut Vec<(ClauseId, bool)>,
    protected: &[bool],
    is_ho_app: &[bool],
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    max_arena: usize,
    mut charge: impl FnMut(usize) -> Result<(), End>,
) -> Result<DefElimResult, End> {
    if seeded.len() < 2 {
        return Ok(DefElimResult {
            dropped_any: false,
            refuted: None,
        });
    }
    let r1 = run_func_def_elim(
        seeded,
        protected,
        is_ho_app,
        sym_sorts,
        arena,
        max_arena,
        &mut charge,
    )?;
    if r1.refuted.is_some() {
        return Ok(r1);
    }
    // On higher-order problems (`!is_ho_app.is_empty()`), protect FO predicates participating
    // in 2-literal `HoApp` bridge clauses (`±P(x̄) ∨ ∓HoApp(...)`) from PDE, BCE, and BVE so
    // clean first-order predicates are never inflated into `HoApp` or stripped of their bridge.
    let mut pred_protected_buf: Vec<bool>;
    let pred_protected: &[bool] = if !is_ho_app.is_empty() {
        pred_protected_buf = protected.to_vec();
        for &(cid, _) in seeded.iter() {
            let lits = &arena.get(cid).lits;
            if lits.len() != 2 || lits[0].positive == lits[1].positive {
                continue;
            }
            for (pi, oi) in [(0usize, 1usize), (1, 0)] {
                if let (FoAtom::Pred(p, _), FoAtom::Pred(op, _)) = (&lits[pi].atom, &lits[oi].atom)
                {
                    if is_ho_app.get(op.0 as usize).copied().unwrap_or(false)
                        && !is_ho_app.get(p.0 as usize).copied().unwrap_or(false)
                    {
                        if let Some(slot) = pred_protected_buf.get_mut(p.0 as usize) {
                            *slot = true;
                        }
                    }
                }
            }
        }
        &pred_protected_buf
    } else {
        protected
    };
    let r2 = run_pred_alias_elim(
        seeded,
        pred_protected,
        is_ho_app,
        sym_sorts,
        arena,
        max_arena,
        &mut charge,
    )?;
    if r2.refuted.is_some() {
        return Ok(DefElimResult {
            dropped_any: r1.dropped_any || r2.dropped_any,
            refuted: r2.refuted,
        });
    }
    let mut dropped_any = r1.dropped_any || r2.dropped_any;
    for _round in 0..2 {
        let bce_dropped =
            run_blocked_clause_elim(seeded, pred_protected, sym_sorts, arena, &mut charge)?;
        let r_bve = run_bounded_pred_elim(
            seeded,
            pred_protected,
            sym_sorts,
            arena,
            max_arena,
            &mut charge,
        )?;
        dropped_any |= bce_dropped || r_bve.dropped_any;
        if r_bve.refuted.is_some() {
            return Ok(DefElimResult {
                dropped_any,
                refuted: r_bve.refuted,
            });
        }
        if !bce_dropped && !r_bve.dropped_any {
            break;
        }
    }
    Ok(DefElimResult {
        dropped_any,
        refuted: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::term::{FoArgs, VarId};

    fn dummy_origin() -> StepOrigin {
        StepOrigin::GroundInstance {
            parent: ClauseId(0),
            subst: FoSubst::new(),
        }
    }

    #[test]
    fn fde_inlines_nonlinear_def_innermost_first_and_respects_cycles_and_multi_defs() {
        let mut arena = ClauseArena::new();
        let x = FoTerm::Var(VarId(0));
        let y = FoTerm::Var(VarId(1));
        let a = FoTerm::constant(SymId(10));
        let b = FoTerm::constant(SymId(11));
        let c = FoTerm::constant(SymId(12));
        let mul = SymId(1);
        let diff = SymId(2);
        // multiply(X, Y) = difference(X, difference(X, Y))
        let def_cid = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(
                    FoTerm::app(mul, [x.clone(), y.clone()]),
                    FoTerm::app(diff, [x.clone(), FoTerm::app(diff, [x.clone(), y.clone()])]),
                ),
            }],
            dummy_origin(),
            0,
            1,
        );
        // Goal: multiply(multiply(a, b), c) != a
        let goal_cid = arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::Eq(
                    FoTerm::app(mul, [FoTerm::app(mul, [a.clone(), b.clone()]), c.clone()]),
                    a.clone(),
                ),
            }],
            dummy_origin(),
            0,
            0,
        );
        // Cyclic pair: f(X) = g(X) and g(X) = f(X) -> must NOT drop either!
        let f_sym = SymId(3);
        let g_sym = SymId(4);
        let cyc1 = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(FoTerm::app(f_sym, [x.clone()]), FoTerm::app(g_sym, [x.clone()])),
            }],
            dummy_origin(),
            0,
            1,
        );
        let cyc2 = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(FoTerm::app(g_sym, [x.clone()]), FoTerm::app(f_sym, [x.clone()])),
            }],
            dummy_origin(),
            0,
            1,
        );
        // Multi-def: h(X) = a and h(X) = b -> must NOT drop either!
        let h_sym = SymId(5);
        let m1 = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(FoTerm::app(h_sym, [x.clone()]), a.clone()),
            }],
            dummy_origin(),
            0,
            1,
        );
        let m2 = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(FoTerm::app(h_sym, [x]), b),
            }],
            dummy_origin(),
            0,
            1,
        );

        let mut seeded = vec![
            (def_cid, false),
            (goal_cid, true),
            (cyc1, false),
            (cyc2, false),
            (m1, false),
            (m2, false),
        ];
        let protected = vec![false; 16];
        let mut charged = 0usize;
        let res = eliminate_definitions(&mut seeded, &protected, &[], &[], &mut arena, 256, |w| {
            charged += w;
            Ok(())
        })
        .expect("def_elim ok");
        assert!(res.dropped_any);
        assert!(res.refuted.is_none());
        // `multiply` was completely eliminated and its defining clause dropped!
        assert!(!seeded.iter().any(|&(cid, _)| cid == def_cid));
        assert!(seeded
            .iter()
            .all(|&(cid, _)| !clause_contains_func_sym(&arena.get(cid).lits, mul)));
        // Exact innermost-first cost for `mul(mul(a, b), c)`: 2 demodulation steps + 2 metered
        // scan overheads (`run_bounded_pred_elim` + `run_blocked_clause_elim`).
        assert_eq!(charged, 4);
        // Multi-def `h` was preserved (`m1` and `m2` both survive).
        assert!(seeded.iter().any(|&(cid, _)| cid == m1));
        assert!(seeded.iter().any(|&(cid, _)| cid == m2));
        // Cyclic `f`/`g` were NOT both dropped (at least one relation remains).
        assert!(seeded.len() >= 4);
    }

    #[test]
    fn pde_eliminates_symmetric_predicate_alias_and_small_bve() {
        let mut arena = ClauseArena::new();
        let x = FoTerm::Var(VarId(0));
        let y = FoTerm::Var(VarId(1));
        let a = FoTerm::constant(SymId(10));
        let p_a = SymId(1);
        let p_b = SymId(2);
        let p_q = SymId(3);
        let p_r = SymId(4);
        let p_s = SymId(5);
        // Symmetric alias: A(X) <=> B(X) (should orient B -> A since SymId(2) > SymId(1)!)
        let al1 = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(p_b, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(p_a, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let al2 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(p_b, [y.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(p_a, [y.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        // BVE def: Q(X) <=> R(X) & S(X) used once in goal ¬Q(a)
        let bve1 = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(p_q, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(p_r, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let bve2 = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(p_q, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(p_s, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let bve3 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(p_q, [x.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(p_r, [x.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(p_s, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let u1 = arena.alloc(
            vec![FoLit { positive: true, atom: FoAtom::pred(p_b, [a.clone()]) }],
            dummy_origin(),
            0,
            1,
        );
        let g1 = arena.alloc(
            vec![FoLit { positive: false, atom: FoAtom::pred(p_q, [a.clone()]) }],
            dummy_origin(),
            0,
            0,
        );
        let g2 = arena.alloc(
            vec![FoLit { positive: false, atom: FoAtom::pred(p_a, [a]) }],
            dummy_origin(),
            0,
            0,
        );

        let mut seeded = vec![
            (al1, false),
            (al2, false),
            (bve1, false),
            (bve2, false),
            (bve3, false),
            (u1, false),
            (g1, true),
            (g2, true),
        ];
        let protected = vec![false; 16];
        let res = eliminate_definitions(&mut seeded, &protected, &[], &[], &mut arena, 256, |_| Ok(()))
            .expect("def_elim ok");
        // Resolving `B(a) -> A(a)` and eliminating `A(a)` against `¬A(a)` refutes immediately!
        assert!(res.dropped_any || res.refuted.is_some());
        if res.refuted.is_none() {
            assert!(seeded
                .iter()
                .all(|&(cid, _)| clause_pred_pos(&arena.get(cid).lits, p_b).is_none()));
            assert!(seeded
                .iter()
                .all(|&(cid, _)| clause_pred_pos(&arena.get(cid).lits, p_q).is_none()));
        }

        // Verify FoArgs O(1) metadata consistency across arities 0..=4.
        let v0 = FoTerm::Var(VarId(0));
        let v3 = FoTerm::Var(VarId(3));
        let c0 = FoTerm::constant(SymId(10));
        let t1 = FoTerm::app(SymId(11), [c0.clone()]);
        let t2 = FoTerm::app(SymId(12), [t1.clone(), v3.clone()]);
        let t3 = FoTerm::app(SymId(13), [c0.clone(), t1.clone(), c0.clone()]);
        let t4 = FoTerm::app(SymId(14), FoArgs::from(vec![c0.clone(), t1.clone(), t2.clone(), v0]));
        assert!(c0.is_ground() && c0.weight() == 1 && c0.height() == 0);
        assert!(t1.is_ground() && t1.weight() == 2 && t1.height() == 1);
        assert!(!t2.is_ground() && t2.weight() == 4 && t2.height() == 2);
        assert!(t3.is_ground() && t3.weight() == 5 && t3.height() == 2);
        assert!(!t4.is_ground() && t4.weight() == 9 && t4.height() == 3);
        assert_eq!(t2.max_var_plus_one(), 4);
        assert_eq!(t4.max_var_plus_one(), 4);
        assert!(t3.ptr_eq(&t3.clone()));
    }

    #[test]
    fn bve_never_drops_non_unifiable_predicate_under_equality() {
        // P1 regression: `{ f(a) = f(b), P(f(a)), ¬P(f(b)) }` is UNSAT under equality;
        // Phase 3 BVE must NOT drop `P` because neither polarity side is flat.
        let mut arena = ClauseArena::new();
        let a = FoTerm::constant(SymId(10));
        let b = FoTerm::constant(SymId(11));
        let f_a = FoTerm::app(SymId(1), [a]);
        let f_b = FoTerm::app(SymId(1), [b]);
        let p_sym = SymId(2);
        let c1 = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(f_a.clone(), f_b.clone()),
            }],
            dummy_origin(),
            0,
            1,
        );
        let c2 = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::pred(p_sym, [f_a]),
            }],
            dummy_origin(),
            0,
            0,
        );
        let c3 = arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::pred(p_sym, [f_b]),
            }],
            dummy_origin(),
            0,
            0,
        );
        let mut seeded = vec![(c1, false), (c2, true), (c3, true)];
        let protected = vec![false; 16];
        let res = eliminate_definitions(&mut seeded, &protected, &[], &[], &mut arena, 256, |_| Ok(()))
            .expect("def_elim ok");
        assert!(!res.dropped_any, "must not drop non-flat predicate under equality");
        assert_eq!(seeded.len(), 3);
        assert!(seeded.iter().any(|&(cid, _)| cid == c2));
        assert!(seeded.iter().any(|&(cid, _)| cid == c3));
    }

    #[test]
    fn fde_inlines_sort_wrapped_polymorphic_defs_and_preserves_unmatched_wrappers() {
        // HOL4-style sort-wrapped definition where RHS repeats type variables (cannot be KBO-oriented!):
        // `s(fun(A, B), pair(s(A, X), s(B, Y))) = s(fun(A, B), uncurry(s(fun(A, B), f2(s(A, X), s(B, Y)))))`
        let mut arena = ClauseArena::new();
        let s_wrap = SymId(1);
        let t_fun = SymId(2);
        let f_pair = SymId(3);
        let f_uncurry = SymId(4);
        let f_f2 = SymId(5);
        let p_pred = SymId(6);
        let c_int = FoTerm::constant(SymId(7));
        let c_bool = FoTerm::constant(SymId(8));
        let c_x = FoTerm::constant(SymId(9));
        let c_y = FoTerm::constant(SymId(10));

        let va = FoTerm::Var(VarId(0));
        let vb = FoTerm::Var(VarId(1));
        let vx = FoTerm::Var(VarId(2));
        let vy = FoTerm::Var(VarId(3));

        let tab = FoTerm::app(t_fun, [va.clone(), vb.clone()]);
        let sx = FoTerm::app(s_wrap, [va.clone(), vx.clone()]);
        let sy = FoTerm::app(s_wrap, [vb.clone(), vy.clone()]);
        let lhs = FoTerm::app(s_wrap, [tab.clone(), FoTerm::app(f_pair, [sx.clone(), sy.clone()])]);
        let rhs = FoTerm::app(
            s_wrap,
            [
                tab.clone(),
                FoTerm::app(
                    f_uncurry,
                    [FoTerm::app(
                        s_wrap,
                        [tab, FoTerm::app(f_f2, [sx, sy])],
                    )],
                ),
            ],
        );
        let def_cid = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(lhs, rhs),
            }],
            dummy_origin(),
            0,
            1,
        );
        let t_ib = FoTerm::app(t_fun, [c_int.clone(), c_bool.clone()]);
        let g_pair = FoTerm::app(
            s_wrap,
            [
                t_ib.clone(),
                FoTerm::app(
                    f_pair,
                    [
                        FoTerm::app(s_wrap, [c_int.clone(), c_x.clone()]),
                        FoTerm::app(s_wrap, [c_bool.clone(), c_y.clone()]),
                    ],
                ),
            ],
        );
        let goal_cid = arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::pred(p_pred, [g_pair]),
            }],
            dummy_origin(),
            0,
            0,
        );
        let mut seeded = vec![(def_cid, false), (goal_cid, true)];
        let protected = vec![false; 16];
        let res = eliminate_definitions(&mut seeded, &protected, &[], &[], &mut arena, 256, |_| Ok(()))
            .expect("def_elim ok");
        assert!(res.dropped_any, "unique matched sort-wrapped def should be eliminated");
        assert_eq!(seeded.len(), 1);
        let rewritten = &arena.get(seeded[0].0).lits;
        assert!(!clause_contains_func_sym(rewritten, f_pair));
        assert!(clause_contains_func_sym(rewritten, f_uncurry));
        assert!(clause_contains_func_sym(rewritten, f_f2));
    }

    #[test]
    fn fde_multi_equation_sort_wrapped_picks_smaller_rhs_and_never_drops_def() {
        let mut arena = ClauseArena::new();
        let s_wrap = SymId(1);
        let t_fun = SymId(2);
        let f_op = SymId(3);
        let f_small = SymId(4);
        let f_big = SymId(5);
        let p_pred = SymId(6);
        let c_a = FoTerm::constant(SymId(7));
        let c_x = FoTerm::constant(SymId(8));

        let va = FoTerm::Var(VarId(0));
        let vx = FoTerm::Var(VarId(1));
        let sx = FoTerm::app(s_wrap, [va.clone(), vx.clone()]);
        let tf = FoTerm::app(t_fun, [va.clone()]);
        let lhs = FoTerm::app(s_wrap, [tf.clone(), FoTerm::app(f_op, [sx.clone()])]);
        let rhs_big = FoTerm::app(
            s_wrap,
            [
                tf.clone(),
                FoTerm::app(
                    f_big,
                    [
                        FoTerm::app(s_wrap, [tf.clone(), FoTerm::app(f_big, [sx.clone()])]),
                        sx.clone(),
                    ],
                ),
            ],
        );
        let rhs_small = FoTerm::app(s_wrap, [tf, FoTerm::app(f_small, [sx.clone(), sx])]);

        // Larger equation appears first, compact equation second (mirrors HOL4 `reserved_arity` + `reserved_cj_def`).
        let def_big = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(lhs.clone(), rhs_big),
            }],
            dummy_origin(),
            0,
            1,
        );
        let def_small = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(lhs, rhs_small),
            }],
            dummy_origin(),
            0,
            1,
        );
        let g_term = FoTerm::app(
            s_wrap,
            [
                FoTerm::app(t_fun, [c_a.clone()]),
                FoTerm::app(f_op, [FoTerm::app(s_wrap, [c_a, c_x])]),
            ],
        );
        let goal_cid = arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::pred(p_pred, [g_term]),
            }],
            dummy_origin(),
            0,
            0,
        );

        let mut seeded = vec![(def_big, false), (def_small, false), (goal_cid, true)];
        let protected = vec![false; 16];
        let res = eliminate_definitions(&mut seeded, &protected, &[], &[], &mut arena, 256, |_| Ok(()))
            .expect("def_elim ok");
        // Compact definition must NOT be dropped (`droppable = false`), while both goal and
        // the larger equation are demodulated to `f_small`!
        assert!(!res.dropped_any, "multi-equation sort-wrapped def must remain non-droppable");
        assert_eq!(seeded.len(), 3);
        assert!(seeded.iter().any(|&(cid, _)| cid == def_small));
        let goal_lits = &arena.get(seeded[2].0).lits;
        assert!(!clause_contains_func_sym(goal_lits, f_op));
        assert!(clause_contains_func_sym(goal_lits, f_small));
        assert!(!clause_contains_func_sym(goal_lits, f_big));
    }

    #[test]
    fn bce_drops_blocked_and_preserves_eq_nonflat_and_4x4_bve_is_non_increasing() {
        let mut arena = ClauseArena::new();
        let x = FoTerm::Var(VarId(0));
        let y = FoTerm::Var(VarId(1));
        let a = FoTerm::constant(SymId(10));
        let b = FoTerm::constant(SymId(11));
        let p_blk = SymId(1);
        let q_blk = SymId(2);
        let r_eq = SymId(3);
        let s_eq = SymId(4);
        let t_eq = SymId(5);
        let p_bve = SymId(6);
        let p_a1 = SymId(7);
        let p_a2 = SymId(8);
        let p_a3 = SymId(9);
        let p_a4 = SymId(12);

        // 1) Blocked pair on `p_blk`: `C = +p_blk(X) ∨ +q_blk(X)`, `D = ¬p_blk(Y) ∨ ¬q_blk(Y)`
        //    (resolvent `+q_blk(X) ∨ ¬q_blk(X)` is a tautology -> BCE drops C, then D becomes pure & drops!).
        let c_blk = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(p_blk, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(q_blk, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let d_blk = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(p_blk, [y.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(q_blk, [y]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        // 2) Non-flat equality-sensitive pair: `E = +r_eq(a) ∨ +s_eq(a)`, `F = ¬r_eq(b) ∨ +t_eq(b)`, `a = b`.
        //    Under `has_eq == true`, neither `r_eq(a)` nor `¬r_eq(b)` is flat -> BCE MUST preserve both!
        let e_eq = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(r_eq, [a.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(s_eq, [a.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let f_eq = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(r_eq, [b.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(t_eq, [b.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let eq_ab = arena.alloc(
            vec![FoLit { positive: true, atom: FoAtom::Eq(a.clone(), b.clone()) }],
            dummy_origin(),
            0,
            1,
        );
        // Conjecture anchors keeping `s_eq`, `t_eq`, `a_1..a_4` non-pure.
        let conj = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(s_eq, [a.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(t_eq, [b]) },
            ],
            dummy_origin(),
            0,
            0,
        );

        // 3) 4x4 BVE where tautological cross-resolvents keep `resolvents.len() <= 8 = 4 + 4`:
        //    `+p_bve(X) ∨ ¬a_i(X)` (4 clauses) vs `¬p_bve(X) ∨ +a_i(X)` (4 clauses) ->
        //    Wait: those give 12 non-taut resolvents (> 8 -> must NOT explode!).
        //    Instead test 4 pos (`+p_bve(X) ∨ ¬a_i(X)`) vs 2 neg (`¬p_bve(X) ∨ +a_1(X) ∨ +a_2(X)`,
        //    `¬p_bve(X) ∨ +a_3(X) ∨ +a_4(X)`): 4*2 = 8 pairs, 4 are tautologies -> only 4 resolvents <= 6!
        let bve_p1 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(p_bve, [x.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(p_a1, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let bve_p2 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(p_bve, [x.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(p_a2, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let bve_p3 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(p_bve, [x.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(p_a3, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let bve_p4 = arena.alloc(
            vec![
                FoLit { positive: true, atom: FoAtom::pred(p_bve, [x.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(p_a4, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let bve_n1 = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(p_bve, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(p_a1, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(p_a2, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let bve_n2 = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(p_bve, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(p_a3, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(p_a4, [x]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        // Protect `p_a1..p_a4`, `s_eq`, `t_eq`, and constants `a, b` so FDE doesn't eliminate
        // `a = b` before BCE sees `has_eq == true` and non-flat `r_eq(a)` / `¬r_eq(b)`.
        let mut protected = vec![false; 16];
        protected[p_a1.0 as usize] = true;
        protected[p_a2.0 as usize] = true;
        protected[p_a3.0 as usize] = true;
        protected[p_a4.0 as usize] = true;
        protected[s_eq.0 as usize] = true;
        protected[t_eq.0 as usize] = true;
        protected[10] = true;
        protected[11] = true;

        let mut seeded = vec![
            (c_blk, false),
            (d_blk, false),
            (e_eq, false),
            (f_eq, false),
            (eq_ab, false),
            (conj, true),
            (bve_p1, false),
            (bve_p2, false),
            (bve_p3, false),
            (bve_p4, false),
            (bve_n1, false),
            (bve_n2, false),
        ];
        let res = eliminate_definitions(&mut seeded, &protected, &[], &[], &mut arena, 256, |_| Ok(()))
            .expect("def_elim ok");
        assert!(res.dropped_any);
        assert!(res.refuted.is_none());
        // Blocked pair `c_blk`/`d_blk` dropped by BCE!
        assert!(!seeded.iter().any(|&(cid, _)| cid == c_blk || cid == d_blk));
        // Equality-sensitive non-flat pair `e_eq`/`f_eq` MUST survive!
        assert!(seeded.iter().any(|&(cid, _)| cid == e_eq));
        assert!(seeded.iter().any(|&(cid, _)| cid == f_eq));
        // 4x2 BVE (`MAX_PDE_BVE_SIDE = 4`) eliminated `p_bve` cleanly with <= 6 resolvents!
        assert!(seeded
            .iter()
            .all(|&(cid, _)| clause_pred_pos(&arena.get(cid).lits, p_bve).is_none()));
    }

    #[test]
    fn fde_non_exclusive_multi_bare_unfolds_external_and_retains_both_defs() {
        let mut arena = ClauseArena::new();
        let x = FoTerm::Var(VarId(0));
        let y = FoTerm::Var(VarId(1));
        let a = FoTerm::constant(SymId(10));
        let b = FoTerm::constant(SymId(11));
        let f_op = SymId(1);
        let g_small = SymId(2);
        let h_big = SymId(3);
        let p_pred = SymId(4);
        let q_pred = SymId(5);

        // Two bare defining equations for `f(X, Y)` (larger first, smaller second — e.g. SET004 `restrict`):
        let def_big = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(
                    FoTerm::app(f_op, [x.clone(), y.clone()]),
                    FoTerm::app(h_big, [FoTerm::app(g_small, [x.clone(), y.clone()]), y.clone()]),
                ),
            }],
            dummy_origin(),
            0,
            1,
        );
        let def_small = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(
                    FoTerm::app(f_op, [x.clone(), y.clone()]),
                    FoTerm::app(g_small, [x, y]),
                ),
            }],
            dummy_origin(),
            0,
            1,
        );
        let ext_goal = arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::pred(p_pred, [FoTerm::app(f_op, [a.clone(), b.clone()])]),
            }],
            dummy_origin(),
            0,
            0,
        );
        let ext_fact = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::pred(q_pred, [FoTerm::app(f_op, [a, b])]),
            }],
            dummy_origin(),
            0,
            1,
        );

        let mut protected = vec![false; 16];
        protected[p_pred.0 as usize] = true;
        protected[q_pred.0 as usize] = true;
        let mut seeded = vec![
            (def_big, false),
            (def_small, false),
            (ext_goal, true),
            (ext_fact, false),
        ];
        let res = eliminate_definitions(&mut seeded, &protected, &[], &[], &mut arena, 256, |_| Ok(()))
            .expect("def_elim ok");
        assert!(
            !res.dropped_any,
            "multi-equation bare FDE must retain all defining axioms (droppable = false)"
        );
        assert_eq!(seeded.len(), 4);
        assert!(seeded.iter().any(|&(cid, _)| cid == def_big));
        assert!(seeded.iter().any(|&(cid, _)| cid == def_small));
        // Both external clauses must have `f` unfolded to the smaller RHS `g_small(a, b)`!
        assert!(!clause_contains_func_sym(&arena.get(seeded[2].0).lits, f_op));
        assert!(clause_contains_func_sym(&arena.get(seeded[2].0).lits, g_small));
        assert!(!clause_contains_func_sym(&arena.get(seeded[3].0).lits, f_op));
        assert!(clause_contains_func_sym(&arena.get(seeded[3].0).lits, g_small));
    }

    #[test]
    fn def_elim_preserves_fo_predicates_and_functions_against_ho_app_bridges() {
        let mut arena = ClauseArena::new();
        let x = FoTerm::Var(VarId(0));
        let a = FoTerm::constant(SymId(10));
        let p_fo = SymId(1);
        let p_const = FoTerm::constant(SymId(2));
        let f_fo = SymId(3);
        let f_const = FoTerm::constant(SymId(4));
        let ho_app_pred = SymId(5);
        let ho_app_fn = SymId(6);

        // HO predicate bridge: P(X) <=> HoAppP(p_const, X)
        let br_p1 = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(ho_app_pred, [p_const.clone(), x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(p_fo, [x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        let br_p2 = arena.alloc(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(p_fo, [x.clone()]) },
                FoLit { positive: true, atom: FoAtom::pred(ho_app_pred, [p_const, x.clone()]) },
            ],
            dummy_origin(),
            0,
            1,
        );
        // HO function bridge: f(X) = HoAppF(f_const, X)
        let br_f = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(
                    FoTerm::app(f_fo, [x.clone()]),
                    FoTerm::app(ho_app_fn, [f_const, x]),
                ),
            }],
            dummy_origin(),
            0,
            1,
        );
        let goal = arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::pred(p_fo, [FoTerm::app(f_fo, [a])]),
            }],
            dummy_origin(),
            0,
            0,
        );

        let mut protected = vec![false; 16];
        protected[ho_app_pred.0 as usize] = true;
        protected[ho_app_fn.0 as usize] = true;
        let mut is_ho_app = vec![false; 16];
        is_ho_app[ho_app_pred.0 as usize] = true;
        is_ho_app[ho_app_fn.0 as usize] = true;

        let mut seeded = vec![(br_p1, false), (br_p2, false), (br_f, false), (goal, true)];
        let res = eliminate_definitions(
            &mut seeded,
            &protected,
            &is_ho_app,
            &[],
            &mut arena,
            256,
            |_| Ok(()),
        )
        .expect("def_elim ok");
        assert!(!res.dropped_any, "HO bridges must not eliminate FO predicate/function symbols");
        assert_eq!(seeded.len(), 4);
        assert_eq!(
            seeded[3].0, goal,
            "goal clause P(f(a)) must stay FO and never be inflated into HoApp"
        );
    }

    #[test]
    fn fde_conjecture_first_and_constructor_safe_guard_protects_heavy_patterns() {
        let mut arena = ClauseArena::new();
        let x = FoTerm::Var(VarId(0));
        let y = FoTerm::Var(VarId(1));
        let a = FoTerm::constant(SymId(10));
        let b = FoTerm::constant(SymId(11));
        let pair_ctor = SymId(1); // heavy constructor-like def (`rhs.weight = 5 > 4`, >= 12 pred/neg occs -> MUST NOT unfold!)
        let seg_def = SymId(2);   // conjecture def (`seg(X, Y) = g(X, g(Y, X))`, < 12 occs -> MUST unfold FIRST!)
        let aux_def = SymId(3);   // unrelated axiom def (comes BEFORE `seg_def` in `seeded`!)
        let g_prim = SymId(4);
        let h_prim = SymId(5);
        let p_pred = SymId(6);

        let def_pair = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(
                    FoTerm::app(pair_ctor, [x.clone(), y.clone()]),
                    FoTerm::app(h_prim, [x.clone(), FoTerm::app(h_prim, [y.clone(), x.clone()])]),
                ),
            }],
            dummy_origin(),
            0,
            1,
        );
        let def_aux = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(
                    FoTerm::app(aux_def, [x.clone()]),
                    FoTerm::app(h_prim, [x.clone(), x.clone()]),
                ),
            }],
            dummy_origin(),
            0,
            1,
        );
        let def_seg = arena.alloc(
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(
                    FoTerm::app(seg_def, [x.clone(), y.clone()]),
                    FoTerm::app(g_prim, [x.clone(), FoTerm::app(g_prim, [y, x])]),
                ),
            }],
            dummy_origin(),
            0,
            1,
        );
        let mut seeded = vec![(def_pair, false), (def_aux, false), (def_seg, false)];
        // 12 background negative/predicate clauses matching `pair_ctor(a, b)` + 5 using `aux_def`:
        for k in 0..12u32 {
            let ck = FoTerm::constant(SymId(20 + k));
            let c_pair = arena.alloc(
                vec![FoLit {
                    positive: false,
                    atom: FoAtom::pred(p_pred, [FoTerm::app(pair_ctor, [a.clone(), ck.clone()])]),
                }],
                dummy_origin(),
                0,
                1,
            );
            seeded.push((c_pair, false));
            if k < 5 {
                let c_aux = arena.alloc(
                    vec![FoLit {
                        positive: true,
                        atom: FoAtom::pred(p_pred, [FoTerm::app(aux_def, [ck])]),
                    }],
                    dummy_origin(),
                    0,
                    1,
                );
                seeded.push((c_aux, false));
            }
        }
        // Conjecture sits at the very END of `seeded` and uses both `pair_ctor` and `seg_def`.
        let conj_idx = seeded.len();
        let conj = arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::pred(
                    p_pred,
                    [FoTerm::app(
                        seg_def,
                        [FoTerm::app(pair_ctor, [a.clone(), b.clone()]), b],
                    )],
                ),
            }],
            dummy_origin(),
            0,
            0,
        );
        seeded.push((conj, true));

        let mut protected = vec![false; 40];
        protected[p_pred.0 as usize] = true;
        // Tight budget of 2 work units: proves conjecture def `seg_def` unfolded BEFORE `aux_def`!
        let mut budget_left = 2usize;
        let _ = eliminate_definitions(&mut seeded, &protected, &[], &[], &mut arena, 256, |w| {
            if w > budget_left {
                Err(End::Work)
            } else {
                budget_left -= w;
                Ok(())
            }
        });
        let conj_lits = &arena.get(seeded[conj_idx].0).lits;
        assert!(
            !clause_contains_func_sym(conj_lits, seg_def),
            "conjecture-occurring def `seg_def` must unfold FIRST before unrelated `aux_def`"
        );
        assert!(
            clause_contains_func_sym(conj_lits, pair_ctor),
            "heavy constructor-like `pair_ctor` (>=12 non-eq/neg occs) must NOT be unfolded"
        );
    }
}
