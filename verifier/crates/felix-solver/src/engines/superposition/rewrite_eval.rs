//! Sort-directed bounded constructor-term rewrite evaluator (Tier-2/3 refutation pre-pass).
//!
//! Purely structural (zero hardcoded symbol names, pure `std`, `#![forbid(unsafe_code)]`):
//! for equational / functional rewrite specifications with a non-ground negated equality
//! conjecture `L(X̄) != R(X̄)` (1..=3 variables, e.g. QuickCheck/QuickSpec functional
//! counterexample benchmarks in TPTP `SWX`), this pass:
//! 1. Extracts orientable unconditional (`lhs = rhs`), 0-ary constant abbreviations,
//!    and 1..=3-condition Horn equality (`c1_l != c1_r | ... | lhs = rhs`) rewrite rules.
//! 2. Structurally partitions constructors into algebraic datatype sorts via Union-Find
//!    over function argument/return positions and rule variables.
//! 3. Enumerates well-typed ground constructor terms bottom-up by weight (exhaustive at
//!    small weights, per-constructor balanced deterministic sampling at larger weights)
//!    and evaluates `L(t̄)` and `R(t̄)` in memory with a memoized, strictly metered
//!    innermost rewriter (zero `ClauseArena` allocation while searching).
//! 4. On an exact hit `eval(L(t̄)) == eval(R(t̄))`, replays ONLY the winning derivation
//!    into `ClauseArena` using existing `StepOrigin::GroundInstance`,
//!    `StepOrigin::Demodulation`, and `StepOrigin::EqualityResolution` steps (100% 0-TCB).
//!
//! Strictly refutation-only: never certifies `CompleteSat`.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::calculus::{ClauseArena, StepOrigin};
use super::cnf::RawInputClause;
use super::search::SaturationOutcome;
use super::term::{
    ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymId, SymKind, SymTable, VarId, SORT_SET,
};
use super::unify::match_into;
use crate::engines::{share, BudgetTracker};

const MAX_INPUT_CLAUSES: usize = 512;
const MAX_RULE_WEIGHT: usize = 64;
const MAX_EVAL_WEIGHT: usize = 256;
const MAX_EVAL_STEPS_PER_CAND: usize = 384;
const MAX_COND_DEPTH: usize = 6;
const MAX_CACHE_ENTRIES: usize = 32_768;
const MAX_REPLAY_STEPS: usize = 3_072;
const MAX_REPLAY_ARENA: usize = 6_144;

#[derive(Clone)]
struct RewriteRule {
    slot: usize,
    lhs_to_rhs: bool,
    lhs: FoTerm,
    rhs: FoTerm,
    /// Horn equality guards `(cond_lit_idx, cond_l, cond_r)` sorted descending by
    /// `cond_lit_idx` so sequential `EqualityResolution` leaves lower indices invariant.
    conds: Vec<(usize, FoTerm, FoTerm)>,
}

struct XorShift64(u64);

impl XorShift64 {
    fn new() -> Self {
        Self(0x9E37_79B9_7F4A_7C15)
    }

    #[inline]
    fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        (x as usize) % bound
    }
}

struct NegEqGoal {
    slot: usize,
    lhs: FoTerm,
    rhs: FoTerm,
    vars: Vec<VarId>,
}

struct EvalMeter<'a> {
    budget: &'a mut BudgetTracker,
    ops: usize,
    exhausted: bool,
}

impl<'a> EvalMeter<'a> {
    fn new(budget: &'a mut BudgetTracker) -> Self {
        Self {
            budget,
            ops: 0,
            exhausted: false,
        }
    }

    #[inline]
    fn tick(&mut self) -> bool {
        if self.exhausted {
            return false;
        }
        self.ops += 1;
        if self.ops.is_multiple_of(64) && !self.budget.consume_work(1) {
            self.exhausted = true;
            return false;
        }
        true
    }
}

struct SortUf {
    parent: Vec<usize>,
}

impl SortUf {
    fn new() -> Self {
        Self { parent: Vec::new() }
    }

    fn fresh(&mut self) -> usize {
        let id = self.parent.len();
        self.parent.push(id);
        id
    }

    fn find(&mut self, mut x: usize) -> usize {
        let mut root = x;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        while self.parent[x] != root {
            let p = self.parent[x];
            self.parent[x] = root;
            x = p;
        }
        root
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            if ra < rb {
                self.parent[rb] = ra;
            } else {
                self.parent[ra] = rb;
            }
        }
    }
}

fn term_contains_any_sym(term: &FoTerm, syms: &BTreeSet<SymId>) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(s, args) => {
            syms.contains(s) || args.iter().any(|a| term_contains_any_sym(a, syms))
        }
    }
}

fn is_permutative_rule(lhs: &FoTerm, rhs: &FoTerm) -> bool {
    match (lhs, rhs) {
        (FoTerm::App(fl, la), FoTerm::App(fr, ra)) if fl == fr && la.len() == ra.len() => {
            if la.iter().all(|a| matches!(a, FoTerm::Var(_)))
                && ra.iter().all(|a| matches!(a, FoTerm::Var(_)))
            {
                let mut lv: Vec<VarId> = la
                    .iter()
                    .filter_map(|a| match a {
                        FoTerm::Var(v) => Some(*v),
                        _ => None,
                    })
                    .collect();
                let mut rv: Vec<VarId> = ra
                    .iter()
                    .filter_map(|a| match a {
                        FoTerm::Var(v) => Some(*v),
                        _ => None,
                    })
                    .collect();
                lv.sort_unstable();
                rv.sort_unstable();
                return lv == rv;
            }
            false
        }
        _ => false,
    }
}

fn orient_rule(
    slot: usize,
    l: &FoTerm,
    r: &FoTerm,
    conds: &[(usize, &FoTerm, &FoTerm)],
) -> Option<RewriteRule> {
    if l == r || l.weight() > MAX_RULE_WEIGHT || r.weight() > MAX_RULE_WEIGHT {
        return None;
    }
    let mut lv = BTreeSet::new();
    let mut rv = BTreeSet::new();
    l.collect_vars(&mut lv);
    r.collect_vars(&mut rv);
    let mut cv = BTreeSet::new();
    for &(_, cl, cr) in conds {
        if cl.weight() > MAX_RULE_WEIGHT || cr.weight() > MAX_RULE_WEIGHT {
            return None;
        }
        cl.collect_vars(&mut cv);
        cr.collect_vars(&mut cv);
    }
    if lv.iter().any(|v| v.sort() != SORT_SET)
        || rv.iter().any(|v| v.sort() != SORT_SET)
        || cv.iter().any(|v| v.sort() != SORT_SET)
    {
        return None;
    }
    let mut owned_conds: Vec<(usize, FoTerm, FoTerm)> = conds
        .iter()
        .map(|&(i, cl, cr)| (i, cl.clone(), cr.clone()))
        .collect();
    owned_conds.sort_by(|a, b| b.0.cmp(&a.0));
    let l_app = matches!(l, FoTerm::App(_, a) if !a.is_empty());
    let r_app = matches!(r, FoTerm::App(_, a) if !a.is_empty());
    if l_app && rv.is_subset(&lv) && cv.is_subset(&lv) && !is_permutative_rule(l, r) {
        // Avoid orienting reversed ground constant abbreviations (`s(s(z)) = two`) as rules
        // defining a constructor (`s`); those are extracted separately if the 0-ary RHS is not
        // used as a constructor pattern.
        if !r_app && lv.is_empty() && conds.is_empty() && matches!(r, FoTerm::App(_, a) if a.is_empty())
        {
            return None;
        }
        return Some(RewriteRule {
            slot,
            lhs_to_rhs: true,
            lhs: l.clone(),
            rhs: r.clone(),
            conds: owned_conds,
        });
    }
    if !l_app && r_app && lv.is_subset(&rv) && cv.is_subset(&rv) && !is_permutative_rule(r, l) {
        // Avoid orienting ground constant abbreviations (`three = suc(suc(suc(zero)))`)
        // backwards; those are extracted separately if the 0-ary LHS never occurs in patterns.
        if matches!(l, FoTerm::App(_, a) if a.is_empty()) && rv.is_empty() && conds.is_empty() {
            return None;
        }
        return Some(RewriteRule {
            slot,
            lhs_to_rhs: false,
            lhs: r.clone(),
            rhs: l.clone(),
            conds: owned_conds,
        });
    }
    None
}

fn term_contains_sym(term: &FoTerm, target: SymId) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(s, args) => *s == target || args.iter().any(|a| term_contains_sym(a, target)),
    }
}

fn collect_pattern_arg_syms(term: &FoTerm, out: &mut BTreeSet<SymId>) {
    if let FoTerm::App(_, args) = term {
        for a in args {
            collect_all_syms(a, out);
        }
    }
}

fn collect_all_syms(term: &FoTerm, out: &mut BTreeSet<SymId>) {
    if let FoTerm::App(s, args) = term {
        out.insert(*s);
        for a in args {
            collect_all_syms(a, out);
        }
    }
}

fn collect_term_arities<G: Clone + Ord>(
    term: &FoTerm,
    table: &SymTable<G>,
    arities: &mut BTreeMap<SymId, (usize, bool)>,
) {
    if let FoTerm::App(s, args) = term {
        let args_all_set = args.iter().all(|a| table.term_sort(a) == SORT_SET);
        arities
            .entry(*s)
            .and_modify(|(_, ok)| *ok &= args_all_set)
            .or_insert((args.len(), args_all_set));
        for a in args {
            collect_term_arities(a, table, arities);
        }
    }
}

fn infer_term_sort(
    term: &FoTerm,
    sym_nodes: &BTreeMap<SymId, (usize, Vec<usize>)>,
    var_nodes: &mut BTreeMap<VarId, usize>,
    uf: &mut SortUf,
) -> Option<usize> {
    match term {
        FoTerm::Var(v) => Some(*var_nodes.entry(*v).or_insert_with(|| uf.fresh())),
        FoTerm::App(s, args) => {
            let (ret, arg_slots) = sym_nodes.get(s)?.clone();
            if arg_slots.len() != args.len() {
                return None;
            }
            for (a, slot_node) in args.iter().zip(arg_slots.into_iter()) {
                let an = infer_term_sort(a, sym_nodes, var_nodes, uf)?;
                uf.union(an, slot_node);
            }
            Some(ret)
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EvalErr {
    Budget,
    StepLimit,
    Loop,
    Oversize,
}

#[allow(clippy::too_many_arguments)]
fn eval_nf(
    term: &FoTerm,
    rules_by_head: &BTreeMap<SymId, Vec<RewriteRule>>,
    sym_sorts: &[u16],
    cache: &mut HashMap<FoTerm, FoTerm>,
    active: &mut BTreeSet<FoTerm>,
    cond_depth: usize,
    steps_left: &mut usize,
    transient: &mut bool,
    meter: &mut EvalMeter<'_>,
) -> Result<FoTerm, EvalErr> {
    if !meter.tick() {
        return Err(EvalErr::Budget);
    }
    if term.weight() > MAX_EVAL_WEIGHT {
        return Err(EvalErr::Oversize);
    }
    if let Some(hit) = cache.get(term) {
        return Ok(hit.clone());
    }
    if !active.insert(term.clone()) {
        return Err(EvalErr::Loop);
    }
    let mut sub_transient = false;
    let res = (|| -> Result<FoTerm, EvalErr> {
        let cur = match term {
            FoTerm::Var(_) => term.clone(),
            FoTerm::App(s, args) => {
                if args.is_empty() {
                    term.clone()
                } else {
                    let mut new_args = Vec::with_capacity(args.len());
                    for a in args {
                        new_args.push(eval_nf(
                            a,
                            rules_by_head,
                            sym_sorts,
                            cache,
                            active,
                            cond_depth,
                            steps_left,
                            &mut sub_transient,
                            meter,
                        )?);
                    }
                    FoTerm::app(*s, new_args)
                }
            }
        };
        if cur.weight() > MAX_EVAL_WEIGHT {
            return Err(EvalErr::Oversize);
        }
        if let Some(hit) = cache.get(&cur) {
            return Ok(hit.clone());
        }
        let FoTerm::App(head, _) = &cur else {
            return Ok(cur);
        };
        let Some(rules) = rules_by_head.get(head) else {
            return Ok(cur);
        };
        for rule in rules {
            if !meter.tick() {
                return Err(EvalErr::Budget);
            }
            let mut subst = FoSubst::new();
            if !match_into(&rule.lhs, &cur, sym_sorts, &mut subst) {
                continue;
            }
            if !rule.conds.is_empty() {
                if cond_depth >= MAX_COND_DEPTH {
                    sub_transient = true;
                    continue;
                }
                let mut all_conds_ok = true;
                for (_, cl, cr) in &rule.conds {
                    let gcl = subst.apply_term(cl);
                    let gcr = subst.apply_term(cr);
                    let ncl = match eval_nf(
                        &gcl,
                        rules_by_head,
                        sym_sorts,
                        cache,
                        active,
                        cond_depth + 1,
                        steps_left,
                        &mut sub_transient,
                        meter,
                    ) {
                        Ok(t) => t,
                        Err(e @ (EvalErr::Budget | EvalErr::StepLimit)) => return Err(e),
                        Err(EvalErr::Loop | EvalErr::Oversize) => {
                            sub_transient = true;
                            all_conds_ok = false;
                            break;
                        }
                    };
                    let ncr = match eval_nf(
                        &gcr,
                        rules_by_head,
                        sym_sorts,
                        cache,
                        active,
                        cond_depth + 1,
                        steps_left,
                        &mut sub_transient,
                        meter,
                    ) {
                        Ok(t) => t,
                        Err(e @ (EvalErr::Budget | EvalErr::StepLimit)) => return Err(e),
                        Err(EvalErr::Loop | EvalErr::Oversize) => {
                            sub_transient = true;
                            all_conds_ok = false;
                            break;
                        }
                    };
                    if ncl != ncr {
                        all_conds_ok = false;
                        break;
                    }
                }
                if !all_conds_ok {
                    continue;
                }
            }
            if *steps_left == 0 {
                return Err(EvalErr::StepLimit);
            }
            *steps_left -= 1;
            let next = subst.apply_term(&rule.rhs);
            if next == cur {
                continue;
            }
            if next.weight() > MAX_EVAL_WEIGHT {
                return Err(EvalErr::Oversize);
            }
            return eval_nf(
                &next,
                rules_by_head,
                sym_sorts,
                cache,
                active,
                cond_depth,
                steps_left,
                &mut sub_transient,
                meter,
            );
        }
        Ok(cur)
    })();
    active.remove(term);
    *transient |= sub_transient;
    if let Ok(ref nf) = res {
        if cond_depth == 0 && !sub_transient && cache.len() < MAX_CACHE_ENTRIES {
            cache.insert(term.clone(), nf.clone());
        }
    }
    res
}

fn term_at_path<'a>(mut t: &'a FoTerm, path: &[usize]) -> Option<&'a FoTerm> {
    for &idx in path {
        match t {
            FoTerm::App(_, args) => t = args.get(idx)?,
            FoTerm::Var(_) => return None,
        }
    }
    Some(t)
}

fn clause_subterm(
    arena: &ClauseArena,
    cid: ClauseId,
    lit_idx: usize,
    arg_index: usize,
    path: &[usize],
) -> Option<FoTerm> {
    let lit = arena.get(cid).lits.get(lit_idx)?;
    let root = match (&lit.atom, arg_index) {
        (FoAtom::Eq(l, _), 0) => l,
        (FoAtom::Eq(_, r), 1) => r,
        (FoAtom::Pred(_, args), i) => args.get(i)?,
        _ => return None,
    };
    term_at_path(root, path).cloned()
}

/// Deterministically replay the innermost normalization of the ground subterm at
/// `(target_cid, target_lit, arg_index, path)` into `arena`, emitting ONLY standard
/// `GroundInstance`, `Demodulation`, and `EqualityResolution` steps (0-TCB).
#[allow(clippy::too_many_arguments)]
fn replay_normalize_in_clause(
    mut target_cid: ClauseId,
    target_lit: usize,
    arg_index: usize,
    path: &mut Vec<usize>,
    rules_by_head: &BTreeMap<SymId, Vec<RewriteRule>>,
    input_cids: &[ClauseId],
    sym_sorts: &[u16],
    cache: &mut HashMap<FoTerm, FoTerm>,
    cond_depth: usize,
    replay_steps: &mut usize,
    meter: &mut EvalMeter<'_>,
    arena: &mut ClauseArena,
) -> Option<ClauseId> {
    loop {
        if *replay_steps >= MAX_REPLAY_STEPS
            || arena.len() >= MAX_REPLAY_ARENA
            || !meter.tick()
        {
            return None;
        }
        let cur_term = clause_subterm(arena, target_cid, target_lit, arg_index, path)?;
        let FoTerm::App(_, args) = &cur_term else {
            return Some(target_cid);
        };
        let n_args = args.len();
        for i in 0..n_args {
            path.push(i);
            target_cid = replay_normalize_in_clause(
                target_cid,
                target_lit,
                arg_index,
                path,
                rules_by_head,
                input_cids,
                sym_sorts,
                cache,
                cond_depth,
                replay_steps,
                meter,
                arena,
            )?;
            path.pop();
        }
        let cur_term = clause_subterm(arena, target_cid, target_lit, arg_index, path)?;
        if cur_term.weight() > MAX_EVAL_WEIGHT {
            return None;
        }
        let FoTerm::App(head, _) = &cur_term else {
            return Some(target_cid);
        };
        let Some(rules) = rules_by_head.get(head) else {
            return Some(target_cid);
        };
        let mut fired = false;
        for rule in rules {
            let mut matcher = FoSubst::new();
            if !match_into(&rule.lhs, &cur_term, sym_sorts, &mut matcher) {
                continue;
            }
            let rhs_inst = matcher.apply_term(&rule.rhs);
            if rhs_inst == cur_term || rhs_inst.weight() > MAX_EVAL_WEIGHT {
                continue;
            }
            if !rule.conds.is_empty() {
                if cond_depth >= MAX_COND_DEPTH {
                    continue;
                }
                let mut all_conds_ok = true;
                for (_, cl, cr) in &rule.conds {
                    let gcl = matcher.apply_term(cl);
                    let gcr = matcher.apply_term(cr);
                    let mut active = BTreeSet::new();
                    let mut check_steps = MAX_EVAL_STEPS_PER_CAND;
                    let mut check_transient = false;
                    let Ok(ncl) = eval_nf(
                        &gcl,
                        rules_by_head,
                        sym_sorts,
                        cache,
                        &mut active,
                        cond_depth + 1,
                        &mut check_steps,
                        &mut check_transient,
                        meter,
                    ) else {
                        all_conds_ok = false;
                        break;
                    };
                    let Ok(ncr) = eval_nf(
                        &gcr,
                        rules_by_head,
                        sym_sorts,
                        cache,
                        &mut active,
                        cond_depth + 1,
                        &mut check_steps,
                        &mut check_transient,
                        meter,
                    ) else {
                        all_conds_ok = false;
                        break;
                    };
                    if ncl != ncr {
                        all_conds_ok = false;
                        break;
                    }
                }
                if !all_conds_ok {
                    continue;
                }
                // Replay the multi-condition Horn rule into a derived ground unit equation:
                // 1) `GroundInstance(rule, matcher)` -> `[c_i != d_i, ..., lhs_inst = rhs_inst]`
                // 2) For each condition in descending literal-index order: normalize both sides
                //    to `v != v`, then `EqualityResolution` deletes that literal without shifting
                //    any earlier literal indices!
                // 3) `Demodulation` on `target_cid` with the resulting ground unit equation!
                let parent_rule_cid = input_cids[rule.slot];
                let inst_lits: Vec<FoLit> = arena
                    .get(parent_rule_cid)
                    .lits
                    .iter()
                    .map(|l| matcher.apply_lit(l))
                    .collect();
                if arena.len() >= MAX_REPLAY_ARENA {
                    return None;
                }
                let mut cond_cid = arena.alloc(
                    inst_lits,
                    StepOrigin::GroundInstance {
                        parent: parent_rule_cid,
                        subst: matcher,
                    },
                    0,
                    0,
                );
                *replay_steps += 1;
                let mut cpath = Vec::new();
                for &(cond_idx, _, _) in &rule.conds {
                    cpath.clear();
                    cond_cid = replay_normalize_in_clause(
                        cond_cid,
                        cond_idx,
                        0,
                        &mut cpath,
                        rules_by_head,
                        input_cids,
                        sym_sorts,
                        cache,
                        cond_depth + 1,
                        replay_steps,
                        meter,
                        arena,
                    )?;
                    cpath.clear();
                    cond_cid = replay_normalize_in_clause(
                        cond_cid,
                        cond_idx,
                        1,
                        &mut cpath,
                        rules_by_head,
                        input_cids,
                        sym_sorts,
                        cache,
                        cond_depth + 1,
                        replay_steps,
                        meter,
                        arena,
                    )?;
                    let (cond_eq_ok, remaining_lits) = {
                        let ccl = arena.get(cond_cid);
                        let ok = ccl.lits.get(cond_idx).is_some_and(|l| {
                            !l.positive && matches!(&l.atom, FoAtom::Eq(a, b) if a == b)
                        });
                        let rem: Vec<FoLit> = ccl
                            .lits
                            .iter()
                            .enumerate()
                            .filter(|&(i, _)| i != cond_idx)
                            .map(|(_, l)| l.clone())
                            .collect();
                        (ok, rem)
                    };
                    if !cond_eq_ok || arena.len() >= MAX_REPLAY_ARENA {
                        return None;
                    }
                    cond_cid = arena.alloc(
                        remaining_lits,
                        StepOrigin::EqualityResolution {
                            parent: cond_cid,
                            lit: cond_idx,
                            mgu: FoSubst::new(),
                        },
                        0,
                        0,
                    );
                    *replay_steps += 1;
                }
                if arena.get(cond_cid).lits.len() != 1 {
                    return None;
                }
                let unit_eq_cid = cond_cid;
                let mut new_lits = arena.get(target_cid).lits.clone();
                let new_atom = new_lits[target_lit]
                    .atom
                    .replace_at(arg_index, path, &rhs_inst)?;
                new_lits[target_lit].atom = new_atom;
                if arena.len() >= MAX_REPLAY_ARENA {
                    return None;
                }
                target_cid = arena.alloc(
                    new_lits,
                    StepOrigin::Demodulation {
                        eq_c: unit_eq_cid,
                        lhs_to_rhs: rule.lhs_to_rhs,
                        target_c: target_cid,
                        target_lit,
                        arg_index,
                        path: path.clone(),
                        matcher: FoSubst::new(),
                    },
                    0,
                    0,
                );
                *replay_steps += 1;
                fired = true;
                break;
            } else {
                let mut new_lits = arena.get(target_cid).lits.clone();
                let new_atom = new_lits[target_lit]
                    .atom
                    .replace_at(arg_index, path, &rhs_inst)?;
                new_lits[target_lit].atom = new_atom;
                if arena.len() >= MAX_REPLAY_ARENA {
                    return None;
                }
                target_cid = arena.alloc(
                    new_lits,
                    StepOrigin::Demodulation {
                        eq_c: input_cids[rule.slot],
                        lhs_to_rhs: rule.lhs_to_rhs,
                        target_c: target_cid,
                        target_lit,
                        arg_index,
                        path: path.clone(),
                        matcher,
                    },
                    0,
                    0,
                );
                *replay_steps += 1;
                fired = true;
                break;
            }
        }
        if !fired {
            return Some(target_cid);
        }
    }
}

fn enumerate_sorted_terms(
    ctors_by_sort: &BTreeMap<usize, Vec<(SymId, Vec<usize>)>>,
    max_per_sort: usize,
    per_weight_cap: usize,
    max_weight: usize,
    meter: &mut EvalMeter<'_>,
) -> BTreeMap<usize, Vec<FoTerm>> {
    let mut by_sort: BTreeMap<usize, Vec<FoTerm>> = BTreeMap::new();
    let mut by_sort_weight: BTreeMap<(usize, usize), Vec<FoTerm>> = BTreeMap::new();
    let mut seen: BTreeMap<usize, BTreeSet<FoTerm>> = BTreeMap::new();
    let mut rng = XorShift64::new();

    for (&sort, ctors) in ctors_by_sort {
        for (sym, arg_sorts) in ctors {
            if arg_sorts.is_empty() {
                let t = FoTerm::constant(*sym);
                if seen.entry(sort).or_default().insert(t.clone()) {
                    by_sort.entry(sort).or_default().push(t.clone());
                    by_sort_weight.entry((sort, 1)).or_default().push(t);
                }
            }
        }
    }

    for w in 2..=max_weight {
        if meter.exhausted {
            break;
        }
        let budget_w = w - 1;
        for (&sort, ctors) in ctors_by_sort {
            if by_sort.get(&sort).map_or(0, Vec::len) >= max_per_sort {
                continue;
            }
            let non_null_ctors: Vec<&(SymId, Vec<usize>)> = ctors
                .iter()
                .filter(|(_, a)| !a.is_empty() && a.len() <= 3)
                .collect();
            if non_null_ctors.is_empty() {
                continue;
            }
            let remaining_sort = max_per_sort.saturating_sub(by_sort.get(&sort).map_or(0, Vec::len));
            let w_cap = per_weight_cap.min(remaining_sort);
            let per_ctor_cap = (w_cap / non_null_ctors.len()).max(16).min(w_cap);
            let mut added_w = 0usize;

            for &(sym, ref arg_sorts) in &non_null_ctors {
                if meter.exhausted || added_w >= w_cap {
                    break;
                }
                let ctor_limit = per_ctor_cap.min(w_cap - added_w);
                let mut ctor_added = 0usize;
                match arg_sorts.len() {
                    1 => {
                        let Some(c0) = by_sort_weight.get(&(arg_sorts[0], budget_w)).cloned()
                        else {
                            continue;
                        };
                        if c0.len() <= ctor_limit {
                            for a0 in c0 {
                                if !meter.tick() || ctor_added >= ctor_limit {
                                    break;
                                }
                                let t = FoTerm::app(*sym, [a0]);
                                if seen.entry(sort).or_default().insert(t.clone()) {
                                    by_sort.entry(sort).or_default().push(t.clone());
                                    by_sort_weight.entry((sort, w)).or_default().push(t);
                                    ctor_added += 1;
                                    added_w += 1;
                                }
                            }
                        } else {
                            // Deterministic strided + random sample over `c0`.
                            let attempts = ctor_limit * 2;
                            for _ in 0..attempts {
                                if !meter.tick() || ctor_added >= ctor_limit {
                                    break;
                                }
                                let a0 = c0[rng.next_usize(c0.len())].clone();
                                let t = FoTerm::app(*sym, [a0]);
                                if seen.entry(sort).or_default().insert(t.clone()) {
                                    by_sort.entry(sort).or_default().push(t.clone());
                                    by_sort_weight.entry((sort, w)).or_default().push(t);
                                    ctor_added += 1;
                                    added_w += 1;
                                }
                            }
                        }
                    }
                    2 => {
                        let mut splits: Vec<(usize, usize, usize)> = Vec::new();
                        let mut total_pairs = 0usize;
                        for w0 in 1..budget_w {
                            let w1 = budget_w - w0;
                            let n0 = by_sort_weight.get(&(arg_sorts[0], w0)).map_or(0, Vec::len);
                            let n1 = by_sort_weight.get(&(arg_sorts[1], w1)).map_or(0, Vec::len);
                            if n0 > 0 && n1 > 0 {
                                splits.push((w0, w1, n0.saturating_mul(n1)));
                                total_pairs = total_pairs.saturating_add(n0.saturating_mul(n1));
                            }
                        }
                        if splits.is_empty() {
                            continue;
                        }
                        if total_pairs <= ctor_limit {
                            for (w0, w1, _) in splits {
                                if meter.exhausted || ctor_added >= ctor_limit {
                                    break;
                                }
                                let c0 = by_sort_weight[&(arg_sorts[0], w0)].clone();
                                let c1 = by_sort_weight[&(arg_sorts[1], w1)].clone();
                                for a0 in &c0 {
                                    for a1 in &c1 {
                                        if !meter.tick() || ctor_added >= ctor_limit {
                                            break;
                                        }
                                        let t = FoTerm::app(*sym, [a0.clone(), a1.clone()]);
                                        if seen.entry(sort).or_default().insert(t.clone()) {
                                            by_sort.entry(sort).or_default().push(t.clone());
                                            by_sort_weight.entry((sort, w)).or_default().push(t);
                                            ctor_added += 1;
                                            added_w += 1;
                                        }
                                    }
                                    if meter.exhausted || ctor_added >= ctor_limit {
                                        break;
                                    }
                                }
                            }
                        } else {
                            // Fair deterministic stratified sampling across all valid weight splits!
                            let attempts = ctor_limit * 3;
                            for step in 0..attempts {
                                if !meter.tick() || ctor_added >= ctor_limit {
                                    break;
                                }
                                let (w0, w1, _) = splits[step % splits.len()];
                                let c0 = &by_sort_weight[&(arg_sorts[0], w0)];
                                let c1 = &by_sort_weight[&(arg_sorts[1], w1)];
                                let a0 = c0[rng.next_usize(c0.len())].clone();
                                let a1 = c1[rng.next_usize(c1.len())].clone();
                                let t = FoTerm::app(*sym, [a0, a1]);
                                if seen.entry(sort).or_default().insert(t.clone()) {
                                    by_sort.entry(sort).or_default().push(t.clone());
                                    by_sort_weight.entry((sort, w)).or_default().push(t);
                                    ctor_added += 1;
                                    added_w += 1;
                                }
                            }
                        }
                    }
                    3 => {
                        let mut splits: Vec<(usize, usize, usize, usize)> = Vec::new();
                        let mut total_triples = 0usize;
                        for w0 in 1..budget_w {
                            for w1 in 1..(budget_w - w0) {
                                let w2 = budget_w - w0 - w1;
                                let n0 = by_sort_weight.get(&(arg_sorts[0], w0)).map_or(0, Vec::len);
                                let n1 = by_sort_weight.get(&(arg_sorts[1], w1)).map_or(0, Vec::len);
                                let n2 = by_sort_weight.get(&(arg_sorts[2], w2)).map_or(0, Vec::len);
                                if n0 > 0 && n1 > 0 && n2 > 0 {
                                    let prod = n0.saturating_mul(n1).saturating_mul(n2);
                                    splits.push((w0, w1, w2, prod));
                                    total_triples = total_triples.saturating_add(prod);
                                }
                            }
                        }
                        if splits.is_empty() {
                            continue;
                        }
                        if total_triples <= ctor_limit {
                            for (w0, w1, w2, _) in splits {
                                if meter.exhausted || ctor_added >= ctor_limit {
                                    break;
                                }
                                let c0 = by_sort_weight[&(arg_sorts[0], w0)].clone();
                                let c1 = by_sort_weight[&(arg_sorts[1], w1)].clone();
                                let c2 = by_sort_weight[&(arg_sorts[2], w2)].clone();
                                for a0 in &c0 {
                                    for a1 in &c1 {
                                        for a2 in &c2 {
                                            if !meter.tick() || ctor_added >= ctor_limit {
                                                break;
                                            }
                                            let t = FoTerm::app(
                                                *sym,
                                                [a0.clone(), a1.clone(), a2.clone()],
                                            );
                                            if seen.entry(sort).or_default().insert(t.clone()) {
                                                by_sort.entry(sort).or_default().push(t.clone());
                                                by_sort_weight
                                                    .entry((sort, w))
                                                    .or_default()
                                                    .push(t);
                                                ctor_added += 1;
                                                added_w += 1;
                                            }
                                        }
                                        if meter.exhausted || ctor_added >= ctor_limit {
                                            break;
                                        }
                                    }
                                    if meter.exhausted || ctor_added >= ctor_limit {
                                        break;
                                    }
                                }
                            }
                        } else {
                            let attempts = ctor_limit * 3;
                            for step in 0..attempts {
                                if !meter.tick() || ctor_added >= ctor_limit {
                                    break;
                                }
                                let (w0, w1, w2, _) = splits[step % splits.len()];
                                let c0 = &by_sort_weight[&(arg_sorts[0], w0)];
                                let c1 = &by_sort_weight[&(arg_sorts[1], w1)];
                                let c2 = &by_sort_weight[&(arg_sorts[2], w2)];
                                let a0 = c0[rng.next_usize(c0.len())].clone();
                                let a1 = c1[rng.next_usize(c1.len())].clone();
                                let a2 = c2[rng.next_usize(c2.len())].clone();
                                let t = FoTerm::app(*sym, [a0, a1, a2]);
                                if seen.entry(sort).or_default().insert(t.clone()) {
                                    by_sort.entry(sort).or_default().push(t.clone());
                                    by_sort_weight.entry((sort, w)).or_default().push(t);
                                    ctor_added += 1;
                                    added_w += 1;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    by_sort
}

fn attempt<G: Clone + Ord>(
    inputs: &[RawInputClause],
    table: &SymTable<G>,
    tier3: bool,
    meter: &mut EvalMeter<'_>,
) -> Option<(ClauseArena, ClauseId)> {
    let sym_sorts = table.ret_sorts_vec();
    let mut rules_by_head: BTreeMap<SymId, Vec<RewriteRule>> = BTreeMap::new();
    let mut neg_goals: Vec<NegEqGoal> = Vec::new();
    let mut arities: BTreeMap<SymId, (usize, bool)> = BTreeMap::new();
    let mut total_rules = 0usize;

    // Ground unconditional equations between a compound app and a 0-ary constant
    // (`(slot, app_term, const_sym, app_on_lhs)`), deferred until all other rules are scanned
    // so base cases (`notb(btrue) = bfalse`, `len(nil) = zero`) are cleanly distinguished
    // from constant abbreviations (`two = s(s(z))` or reversed `s(s(z)) = two`).
    let mut ground_app_const_eqs: Vec<(usize, FoTerm, SymId, bool)> = Vec::new();
    for (slot, cl) in inputs.iter().enumerate() {
        if !meter.tick() {
            return None;
        }
        match cl.lits.as_slice() {
            [lit] => {
                if let FoAtom::Eq(l, r) = &lit.atom {
                    if table.term_sort(l) != SORT_SET || table.term_sort(r) != SORT_SET {
                        continue;
                    }
                    collect_term_arities(l, table, &mut arities);
                    collect_term_arities(r, table, &mut arities);
                    if lit.positive {
                        if let Some(rule) = orient_rule(slot, l, r, &[]) {
                            if let Some(h) = rule.lhs.head_sym() {
                                rules_by_head.entry(h).or_default().push(rule);
                                total_rules += 1;
                            }
                        } else if let (FoTerm::App(ls, la), FoTerm::App(rs, ra)) = (l, r) {
                            if la.is_empty() && !ra.is_empty() && r.weight() <= MAX_RULE_WEIGHT {
                                let mut rv = BTreeSet::new();
                                r.collect_vars(&mut rv);
                                if rv.is_empty() {
                                    ground_app_const_eqs.push((slot, r.clone(), *ls, false));
                                }
                            } else if !la.is_empty() && ra.is_empty() && l.weight() <= MAX_RULE_WEIGHT
                            {
                                let mut lv = BTreeSet::new();
                                l.collect_vars(&mut lv);
                                if lv.is_empty() {
                                    ground_app_const_eqs.push((slot, l.clone(), *rs, true));
                                }
                            }
                        }
                    } else {
                        let mut vs = BTreeSet::new();
                        l.collect_vars(&mut vs);
                        r.collect_vars(&mut vs);
                        if !vs.is_empty()
                            && vs.len() <= 3
                            && vs.iter().all(|v| v.sort() == SORT_SET)
                        {
                            neg_goals.push(NegEqGoal {
                                slot,
                                lhs: l.clone(),
                                rhs: r.clone(),
                                vars: vs.into_iter().collect(),
                            });
                        }
                    }
                }
            }
            lits if lits.len() >= 2 && lits.len() <= 4 => {
                let mut pos_lit: Option<&FoLit> = None;
                let mut cond_refs: Vec<(usize, &FoTerm, &FoTerm)> = Vec::new();
                let mut valid = true;
                for (li, lit) in lits.iter().enumerate() {
                    let FoAtom::Eq(al, ar) = &lit.atom else {
                        valid = false;
                        break;
                    };
                    if table.term_sort(al) != SORT_SET || table.term_sort(ar) != SORT_SET {
                        valid = false;
                        break;
                    }
                    if lit.positive {
                        if pos_lit.is_some() {
                            valid = false;
                            break;
                        }
                        pos_lit = Some(lit);
                    } else {
                        cond_refs.push((li, al, ar));
                    }
                }
                if valid && !cond_refs.is_empty() {
                    if let Some(eq_lit) = pos_lit {
                        if let FoAtom::Eq(el, er) = &eq_lit.atom {
                            collect_term_arities(el, table, &mut arities);
                            collect_term_arities(er, table, &mut arities);
                            for &(_, cl_l, cl_r) in &cond_refs {
                                collect_term_arities(cl_l, table, &mut arities);
                                collect_term_arities(cl_r, table, &mut arities);
                            }
                            if let Some(rule) = orient_rule(slot, el, er, &cond_refs) {
                                if let Some(h) = rule.lhs.head_sym() {
                                    rules_by_head.entry(h).or_default().push(rule);
                                    total_rules += 1;
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // Orient deferred ground `app = const` / `const = app` equations in two passes:
    // Pass 1: Install clear ground base-case rules (`app_on_lhs && app_head ∉ pat_syms`,
    //         e.g. `notb(btrue) = bfalse`, or `app_head` already defined, e.g. `len(nil) = zero`)
    //         first, adding their LHS pattern arguments (e.g. `btrue`, `bfalse`) to `pat_syms`.
    // Pass 2: Install true constant abbreviations (`const -> app`, e.g. `two = s(s(z))` or
    //         reversed `s(s(z)) = two` where `s ∈ pat_syms`) when `const` is not a constructor
    //         pattern and `app_head` is undefined; otherwise orient normally as `app -> const`.
    if !ground_app_const_eqs.is_empty() {
        let mut pat_syms: BTreeSet<SymId> = BTreeSet::new();
        for rules in rules_by_head.values() {
            for r in rules {
                collect_pattern_arg_syms(&r.lhs, &mut pat_syms);
            }
        }
        let mut deferred_abbrs: Vec<(usize, FoTerm, SymId, bool)> = Vec::new();
        for (slot, app_term, const_sym, app_on_lhs) in ground_app_const_eqs {
            let Some(app_head) = app_term.head_sym() else {
                continue;
            };
            if rules_by_head.contains_key(&app_head)
                || (app_on_lhs && !pat_syms.contains(&app_head))
            {
                collect_pattern_arg_syms(&app_term, &mut pat_syms);
                rules_by_head.entry(app_head).or_default().push(RewriteRule {
                    slot,
                    lhs_to_rhs: app_on_lhs,
                    lhs: app_term,
                    rhs: FoTerm::constant(const_sym),
                    conds: Vec::new(),
                });
                total_rules += 1;
            } else {
                deferred_abbrs.push((slot, app_term, const_sym, app_on_lhs));
            }
        }
        for (slot, app_term, const_sym, app_on_lhs) in deferred_abbrs {
            let Some(app_head) = app_term.head_sym() else {
                continue;
            };
            let is_const_abbr = !rules_by_head.contains_key(&app_head)
                && !rules_by_head.contains_key(&const_sym)
                && !pat_syms.contains(&const_sym)
                && !term_contains_sym(&app_term, const_sym)
                && (pat_syms.contains(&app_head) || !app_on_lhs);
            if is_const_abbr {
                rules_by_head
                    .entry(const_sym)
                    .or_default()
                    .push(RewriteRule {
                        slot,
                        lhs_to_rhs: !app_on_lhs,
                        lhs: FoTerm::constant(const_sym),
                        rhs: app_term,
                        conds: Vec::new(),
                    });
            } else {
                rules_by_head.entry(app_head).or_default().push(RewriteRule {
                    slot,
                    lhs_to_rhs: app_on_lhs,
                    lhs: app_term,
                    rhs: FoTerm::constant(const_sym),
                    conds: Vec::new(),
                });
            }
            total_rules += 1;
        }
    }

    if total_rules < 4 || neg_goals.is_empty() {
        return None;
    }
    let defined_syms: BTreeSet<SymId> = rules_by_head.keys().copied().collect();
    neg_goals.retain(|g| {
        term_contains_any_sym(&g.lhs, &defined_syms)
            || term_contains_any_sym(&g.rhs, &defined_syms)
    });
    if neg_goals.is_empty() {
        return None;
    }

    // Sort rules per head: most specific (highest LHS weight) first, fewer conditions
    // first, then input slot order for determinism.
    for rules in rules_by_head.values_mut() {
        rules.sort_by(|a, b| {
            b.lhs
                .weight()
                .cmp(&a.lhs.weight())
                .then_with(|| a.conds.len().cmp(&b.conds.len()))
                .then_with(|| a.slot.cmp(&b.slot))
        });
    }

    // Structural datatype sort inference via Union-Find.
    let mut uf = SortUf::new();
    let mut sym_nodes: BTreeMap<SymId, (usize, Vec<usize>)> = BTreeMap::new();
    for (&sym, &(ar, _)) in &arities {
        let ret = uf.fresh();
        let arg_slots: Vec<usize> = (0..ar).map(|_| uf.fresh()).collect();
        sym_nodes.insert(sym, (ret, arg_slots));
    }
    for rules in rules_by_head.values() {
        for rule in rules {
            let mut vmap = BTreeMap::new();
            if let (Some(ls), Some(rs)) = (
                infer_term_sort(&rule.lhs, &sym_nodes, &mut vmap, &mut uf),
                infer_term_sort(&rule.rhs, &sym_nodes, &mut vmap, &mut uf),
            ) {
                uf.union(ls, rs);
            }
            for (_, cl, cr) in &rule.conds {
                if let (Some(cls), Some(crs)) = (
                    infer_term_sort(cl, &sym_nodes, &mut vmap, &mut uf),
                    infer_term_sort(cr, &sym_nodes, &mut vmap, &mut uf),
                ) {
                    uf.union(cls, crs);
                }
            }
        }
    }
    let mut goal_var_nodes: Vec<Vec<usize>> = Vec::with_capacity(neg_goals.len());
    for g in &neg_goals {
        let mut vmap = BTreeMap::new();
        if let (Some(ls), Some(rs)) = (
            infer_term_sort(&g.lhs, &sym_nodes, &mut vmap, &mut uf),
            infer_term_sort(&g.rhs, &sym_nodes, &mut vmap, &mut uf),
        ) {
            uf.union(ls, rs);
        }
        let nodes: Vec<usize> = g
            .vars
            .iter()
            .map(|v| *vmap.entry(*v).or_insert_with(|| uf.fresh()))
            .collect();
        goal_var_nodes.push(nodes);
    }

    // Partition well-typed `SORT_SET` constructor symbols (never appearing as any rule LHS
    // root, excluding `HoApp`/non-nullary `Skolem`/`TypedTemplate`/non-`Set`-arg functions)
    // by inferred sort so many-sorted/FOOL problems never build ill-typed ground witnesses.
    let mut ctors_by_sort: BTreeMap<usize, Vec<(SymId, Vec<usize>)>> = BTreeMap::new();
    let mut all_ctors_flat: Vec<(SymId, usize)> = Vec::new();
    for (&sym, (ret, arg_slots)) in &sym_nodes {
        let args_all_set = arities.get(&sym).is_some_and(|&(_, ok)| ok);
        let ctor_kind_ok = match table.kind(sym) {
            SymKind::Original(_) => true,
            SymKind::Skolem { param_sorts, .. } => param_sorts.is_empty(),
            _ => false,
        };
        if defined_syms.contains(&sym)
            || arg_slots.len() > 3
            || !args_all_set
            || !ctor_kind_ok
            || sym_sorts.get(sym.0 as usize).copied().unwrap_or(SORT_SET) != SORT_SET
        {
            continue;
        }
        let r_sort = uf.find(*ret);
        let a_sorts: Vec<usize> = arg_slots.iter().map(|&n| uf.find(n)).collect();
        ctors_by_sort.entry(r_sort).or_default().push((sym, a_sorts));
        if arg_slots.len() <= 2 {
            all_ctors_flat.push((sym, arg_slots.len()));
        }
    }
    if all_ctors_flat.is_empty() {
        return None;
    }

    let max_per_sort = if tier3 { 3_200 } else { 1_600 };
    let per_weight_cap = if tier3 { 256 } else { 160 };
    let max_weight = if tier3 { 14 } else { 11 };
    let terms_by_sort =
        enumerate_sorted_terms(&ctors_by_sort, max_per_sort, per_weight_cap, max_weight, meter);
    if meter.exhausted {
        return None;
    }

    // Untyped fallback pool (used only if a goal variable's inferred sort has 0 constructors).
    let mut fallback_pool: Option<Vec<FoTerm>> = None;

    let max_cands = if tier3 { 6_144usize } else { 3_072usize };
    let mut cache: HashMap<FoTerm, FoTerm> = HashMap::new();
    let mut active: BTreeSet<FoTerm> = BTreeSet::new();

    for (g_idx, g) in neg_goals.iter().enumerate() {
        let mut var_pools: Vec<Vec<FoTerm>> = Vec::with_capacity(g.vars.len());
        let mut pools_ok = true;
        for &vn in &goal_var_nodes[g_idx] {
            let sroot = uf.find(vn);
            let pool = match terms_by_sort.get(&sroot).filter(|v| !v.is_empty()) {
                Some(v) => v.clone(),
                None => fallback_pool
                    .get_or_insert_with(|| {
                        let mut single: BTreeMap<usize, Vec<(SymId, Vec<usize>)>> = BTreeMap::new();
                        for &(sym, ar) in &all_ctors_flat {
                            single.entry(0).or_default().push((sym, vec![0; ar]));
                        }
                        enumerate_sorted_terms(&single, 256, 64, 8, meter)
                            .remove(&0)
                            .unwrap_or_default()
                    })
                    .clone(),
            };
            if pool.is_empty() {
                pools_ok = false;
                break;
            }
            var_pools.push(pool);
        }
        if !pools_ok || meter.exhausted {
            continue;
        }

        let mut tested = 0usize;
        let mut winning_subst: Option<FoSubst> = None;

        let try_subst = |subst: &FoSubst,
                             cache: &mut HashMap<FoTerm, FoTerm>,
                             active: &mut BTreeSet<FoTerm>,
                             meter: &mut EvalMeter<'_>|
         -> bool {
            let gl = subst.apply_term(&g.lhs);
            let gr = subst.apply_term(&g.rhs);
            let mut steps = MAX_EVAL_STEPS_PER_CAND;
            let mut tr_l = false;
            active.clear();
            let Ok(nl) = eval_nf(
                &gl,
                &rules_by_head,
                &sym_sorts,
                cache,
                active,
                0,
                &mut steps,
                &mut tr_l,
                meter,
            ) else {
                return false;
            };
            let mut tr_r = false;
            active.clear();
            let Ok(nr) = eval_nf(
                &gr,
                &rules_by_head,
                &sym_sorts,
                cache,
                active,
                0,
                &mut steps,
                &mut tr_r,
                meter,
            ) else {
                return false;
            };
            nl == nr
        };

        match g.vars.len() {
            1 => {
                for t0 in &var_pools[0] {
                    if tested >= max_cands || meter.exhausted {
                        break;
                    }
                    tested += 1;
                    let mut subst = FoSubst::new();
                    subst.bind(g.vars[0], t0.clone());
                    if try_subst(&subst, &mut cache, &mut active, meter) {
                        winning_subst = Some(subst);
                        break;
                    }
                }
            }
            2 => {
                let n0 = var_pools[0].len();
                let n1 = var_pools[1].len();
                'pair_search: for diag in 0..(n0 + n1).saturating_sub(1) {
                    let i_lo = diag.saturating_sub(n1 - 1);
                    let i_hi = diag.min(n0 - 1);
                    for i in i_lo..=i_hi {
                        if tested >= max_cands || meter.exhausted {
                            break 'pair_search;
                        }
                        let j = diag - i;
                        tested += 1;
                        let mut subst = FoSubst::new();
                        subst.bind(g.vars[0], var_pools[0][i].clone());
                        subst.bind(g.vars[1], var_pools[1][j].clone());
                        if try_subst(&subst, &mut cache, &mut active, meter) {
                            winning_subst = Some(subst);
                            break 'pair_search;
                        }
                    }
                }
            }
            3 => {
                let n0 = var_pools[0].len().min(32);
                let n1 = var_pools[1].len().min(32);
                let n2 = var_pools[2].len().min(32);
                'triple_search: for sum in 0..(n0 + n1 + n2).saturating_sub(2) {
                    for i in 0..=sum.min(n0 - 1) {
                        for j in 0..=(sum - i).min(n1 - 1) {
                            let k = sum - i - j;
                            if k >= n2 {
                                continue;
                            }
                            if tested >= max_cands || meter.exhausted {
                                break 'triple_search;
                            }
                            tested += 1;
                            let mut subst = FoSubst::new();
                            subst.bind(g.vars[0], var_pools[0][i].clone());
                            subst.bind(g.vars[1], var_pools[1][j].clone());
                            subst.bind(g.vars[2], var_pools[2][k].clone());
                            if try_subst(&subst, &mut cache, &mut active, meter) {
                                winning_subst = Some(subst);
                                break 'triple_search;
                            }
                        }
                    }
                }
            }
            _ => {}
        }

        if let Some(subst) = winning_subst {
            // Replay ONLY the winning witness into a clean `ClauseArena` (100% 0-TCB).
            let mut arena = ClauseArena::new();
            let mut input_cids: Vec<ClauseId> = Vec::with_capacity(inputs.len());
            for cl in inputs {
                input_cids.push(arena.alloc(
                    cl.lits.clone(),
                    StepOrigin::Input(cl.meta.clone()),
                    0,
                    0,
                ));
            }
            let parent_goal = input_cids[g.slot];
            let inst_lits = vec![FoLit {
                positive: false,
                atom: FoAtom::Eq(subst.apply_term(&g.lhs), subst.apply_term(&g.rhs)),
            }];
            let mut cur = arena.alloc(
                inst_lits,
                StepOrigin::GroundInstance {
                    parent: parent_goal,
                    subst,
                },
                0,
                0,
            );
            let mut replay_steps = 0usize;
            let mut path = Vec::new();
            cur = replay_normalize_in_clause(
                cur,
                0,
                0,
                &mut path,
                &rules_by_head,
                &input_cids,
                &sym_sorts,
                &mut cache,
                0,
                &mut replay_steps,
                meter,
                &mut arena,
            )?;
            path.clear();
            cur = replay_normalize_in_clause(
                cur,
                0,
                1,
                &mut path,
                &rules_by_head,
                &input_cids,
                &sym_sorts,
                &mut cache,
                0,
                &mut replay_steps,
                meter,
                &mut arena,
            )?;
            let eq_matched = arena.get(cur).lits.first().is_some_and(|l| {
                !l.positive && matches!(&l.atom, FoAtom::Eq(a, b) if a == b)
            });
            if eq_matched && arena.len() < MAX_REPLAY_ARENA {
                let empty = arena.alloc(
                    Vec::new(),
                    StepOrigin::EqualityResolution {
                        parent: cur,
                        lit: 0,
                        mgu: FoSubst::new(),
                    },
                    0,
                    0,
                );
                return Some((arena, empty));
            }
        }
    }
    None
}

/// Fast zero-allocation pre-filter: returns `true` iff `inputs` contains at least 4
/// positive equational clauses (`1..=4` literals) and at least 1 non-ground unit
/// negative equality literal (avoiding probe overhead on non-equational problems).
pub(super) fn eligible(inputs: &[RawInputClause]) -> bool {
    if inputs.len() < 5 || inputs.len() > MAX_INPUT_CLAUSES {
        return false;
    }
    let mut pos_eqs = 0usize;
    let mut has_neg_nonground_eq = false;
    for cl in inputs {
        match cl.lits.as_slice() {
            [lit] => {
                if let FoAtom::Eq(l, r) = &lit.atom {
                    if lit.positive {
                        pos_eqs += 1;
                    } else if !l.is_ground() || !r.is_ground() {
                        has_neg_nonground_eq = true;
                    }
                }
            }
            lits if lits.len() >= 2 && lits.len() <= 4 => {
                let mut pos_cnt = 0usize;
                let mut all_eq = true;
                for lit in lits {
                    if !matches!(lit.atom, FoAtom::Eq(_, _)) {
                        all_eq = false;
                        break;
                    }
                    if lit.positive {
                        pos_cnt += 1;
                    }
                }
                if all_eq && pos_cnt == 1 {
                    pos_eqs += 1;
                }
            }
            _ => {}
        }
        if pos_eqs >= 4 && has_neg_nonground_eq {
            return true;
        }
    }
    false
}

pub(super) fn probe<G: Clone + Ord>(
    inputs: &[RawInputClause],
    table: &SymTable<G>,
    budget: &mut BudgetTracker,
) -> Option<SaturationOutcome> {
    if !budget.is_tier2() || !eligible(inputs) {
        return None;
    }
    let tier3 = budget.is_tier3();
    let cap = if tier3 {
        share(budget.remaining_work(), 1, 12).min(32_768)
    } else {
        share(budget.remaining_work(), 1, 16).min(12_288)
    };
    if cap < 64 {
        return None;
    }
    let mut slice = budget.with_work_cap(cap);
    let mut meter = EvalMeter::new(&mut slice);
    let result = attempt(inputs, table, tier3, &mut meter);
    let work_used = budget.settle(cap, &slice);
    result.map(|(arena, empty_clause)| {
        let clauses_generated = arena.len();
        SaturationOutcome::Refuted {
            arena,
            empty_clause,
            work_used,
            clauses_generated,
        }
    })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use super::super::cnf::{CnfStep, InputClauseMeta, InputSource};
    use super::super::term::SORT_PROP;
    use crate::SolverBudget;
    use felix_core::{CanonicalTerm, CoreType};

    #[test]
    fn probe_directly_refutes_ground_base_cases_reversed_abbr_and_many_sorted_distractor() {
        let mut table: SymTable<u32> = SymTable::new();
        let prop_sort = table.intern_sort(&CoreType::Prop).expect("prop sort");
        let z = table.intern_sorted(CanonicalTerm::Global(1), 0, SORT_SET);
        let btrue = table.intern_sorted(CanonicalTerm::Global(2), 0, SORT_SET);
        let bfalse = table.intern_sorted(CanonicalTerm::Global(3), 0, SORT_SET);
        let two = table.intern_sorted(CanonicalTerm::Global(4), 0, SORT_SET);
        let s = table.intern_sorted(CanonicalTerm::Global(5), 1, SORT_SET);
        let notb = table.intern_sorted(CanonicalTerm::Global(6), 1, SORT_SET);
        let prop = table.intern_sorted(CanonicalTerm::Global(7), 1, SORT_SET);
        let eq_nat = table.intern_sorted(CanonicalTerm::Global(8), 2, SORT_SET);
        let eq_bool = table.intern_sorted(CanonicalTerm::Global(9), 2, SORT_SET);
        // Many-sorted non-Set-arg distractor: `from_prop : Prop -> Set` + `p0 : Prop`.
        let from_prop = table.intern_sorted(CanonicalTerm::Global(10), 1, SORT_SET);
        let p0 = table.intern_sorted(CanonicalTerm::Global(11), 0, prop_sort);
        assert_eq!(table.sym_ret_sort(p0), SORT_PROP);

        let mk_pos = |l: FoTerm, r: FoTerm| RawInputClause {
            lits: vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(l, r),
            }],
            meta: InputClauseMeta {
                source: InputSource::Hyp(0),
                root_source: InputSource::Hyp(0),
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: false,
            },
        };
        let mk_neg = |l: FoTerm, r: FoTerm| RawInputClause {
            lits: vec![FoLit::neg(FoAtom::Eq(l, r))],
            meta: InputClauseMeta {
                source: InputSource::Hyp(0),
                root_source: InputSource::Hyp(0),
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: true,
            },
        };
        let x = FoTerm::Var(VarId::new(0, SORT_SET));
        let y = FoTerm::Var(VarId::new(1, SORT_SET));
        let z_t = FoTerm::constant(z);
        let bt = FoTerm::constant(btrue);
        let bf = FoTerm::constant(bfalse);
        let two_t = FoTerm::constant(two);
        let inputs = vec![
            // Reversed ground constant abbr `s(s(z)) = two` (must keep `s` as constructor!)
            mk_pos(FoTerm::app(s, [FoTerm::app(s, [z_t.clone()])]), two_t.clone()),
            // Non-Set-arg distractor `from_prop(p0) = z`
            mk_pos(FoTerm::app(from_prop, [FoTerm::constant(p0)]), z_t.clone()),
            // Ground base-case rules `notb(btrue) = bfalse` and `notb(bfalse) = btrue`
            mk_pos(FoTerm::app(notb, [bt.clone()]), bf.clone()),
            mk_pos(FoTerm::app(notb, [bf.clone()]), bt.clone()),
            mk_pos(FoTerm::app(eq_bool, [x.clone(), x.clone()]), bt.clone()),
            mk_pos(FoTerm::app(eq_nat, [x.clone(), x.clone()]), bt.clone()),
            mk_pos(
                FoTerm::app(eq_nat, [FoTerm::app(s, [x.clone()]), FoTerm::app(s, [y.clone()])]),
                FoTerm::app(eq_nat, [x.clone(), y]),
            ),
            mk_pos(FoTerm::app(eq_nat, [z_t.clone(), FoTerm::app(s, [x.clone()])]), bf.clone()),
            mk_pos(FoTerm::app(eq_nat, [FoTerm::app(s, [x.clone()]), z_t]), bf.clone()),
            mk_pos(
                FoTerm::app(prop, [x.clone()]),
                FoTerm::app(notb, [FoTerm::app(eq_nat, [x.clone(), two_t])]),
            ),
            mk_neg(FoTerm::app(eq_bool, [FoTerm::app(prop, [x]), bf]), bt),
        ];

        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let outcome = probe(&inputs, &table, &mut budget);
        assert!(
            matches!(outcome, Some(SaturationOutcome::Refuted { .. })),
            "rewrite_eval::probe itself must directly refute notb + reversed two_rev without fallback"
        );
    }
}
