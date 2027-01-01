//! Seed guarded Horn consequences (positive & signed-guard Mizar/Coq/Isabelle typing &
//! redefinition rules) and constructor equations from ground subterms.

use super::super::calculus::{
    binary_resolve_inferences, derive_constructor_projector_lemma, ClauseArena, InjectivityRule,
    StepOrigin,
};
use super::super::term::{ClauseId, FoArgs, FoAtom, FoLit, FoSubst, FoTerm, SymId, VarId};
use super::super::unify::match_into;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

const MAX_SEED_GROUND_SUBTERMS: usize = 384;
const MAX_SEED_UNARY_UNITS: usize = 64;
const MAX_SEED_GUARD_UNITS: usize = 128;
const MAX_SEED_FWD_UNITS: usize = 48;
const MAX_SEED_GUARD_EQS: usize = 72;
const MAX_SEED_FWD_EQS: usize = 24;
const MAX_FWD_GUARD_STEPS_PER_RULE: usize = 128;
const MAX_SEED_ALIAS_DEMODS: usize = 48;
const MAX_SEED_ALIAS_ATTEMPTS: usize = 256;
const MAX_ALIAS_REWRITE_STEPS: usize = 4;
const MAX_SPEC_PARAMS: usize = 4;
const MAX_PARTIAL_SPEC: usize = 96;

struct SeedMeter<'a, F> {
    ops: usize,
    exhausted: bool,
    charge: &'a mut F,
}

impl<'a, F: FnMut(usize) -> bool> SeedMeter<'a, F> {
    fn new(charge: &'a mut F) -> Self {
        Self {
            ops: 0,
            exhausted: false,
            charge,
        }
    }

    #[inline]
    fn tick(&mut self) -> bool {
        if self.exhausted {
            return false;
        }
        self.ops += 1;
        if self.ops.is_multiple_of(64) && !(self.charge)(1) {
            self.exhausted = true;
            return false;
        }
        true
    }
}

fn term_contains_skolem(term: &FoTerm, is_skolem: &[bool]) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(sym, args) => {
            is_skolem.get(sym.0 as usize).copied().unwrap_or(false)
                || args.iter().any(|a| term_contains_skolem(a, is_skolem))
        }
    }
}

fn term_contains_sym(term: &FoTerm, target: SymId) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(sym, args) => *sym == target || args.iter().any(|a| term_contains_sym(a, target)),
    }
}

fn count_term_vars(term: &FoTerm, counts: &mut BTreeMap<VarId, usize>) {
    match term {
        FoTerm::Var(v) => {
            *counts.entry(*v).or_insert(0) += 1;
        }
        FoTerm::App(_, args) => {
            for a in args {
                count_term_vars(a, counts);
            }
        }
    }
}

/// Returns `true` iff `from -> to` is strictly non-recursive (`from_head` absent from `to`)
/// and variable-linear (exact same variable set, no variable duplicated in `to`).
fn is_safe_linear_alias(from_head: SymId, from: &FoTerm, to: &FoTerm) -> bool {
    if term_contains_sym(to, from_head) {
        return false;
    }
    let mut fc = BTreeMap::new();
    let mut tc = BTreeMap::new();
    count_term_vars(from, &mut fc);
    count_term_vars(to, &mut tc);
    if fc.len() != tc.len() {
        return false;
    }
    tc.iter()
        .all(|(v, &t_cnt)| fc.get(v).is_some_and(|&f_cnt| t_cnt <= f_cnt))
}

fn collect_ground_subterms(term: &FoTerm, out: &mut BTreeSet<FoTerm>) {
    if out.len() >= MAX_SEED_GROUND_SUBTERMS || !term.is_ground() {
        return;
    }
    if let FoTerm::App(_, args) = term {
        out.insert(term.clone());
        for a in args {
            collect_ground_subterms(a, out);
        }
    }
}

struct AliasRule {
    eq_cid: ClauseId,
    lhs_to_rhs: bool,
    from_head: SymId,
    from: FoTerm,
    to: FoTerm,
}

fn find_alias_redex(
    term: &FoTerm,
    rule: &AliasRule,
    is_skolem: &[bool],
    sym_sorts: &[u16],
    path: &mut Vec<usize>,
) -> Option<(FoSubst, FoTerm)> {
    if let FoTerm::App(sym, _) = term {
        if is_skolem.get(sym.0 as usize).copied().unwrap_or(false) {
            return None;
        }
    }
    if term.head_sym() == Some(rule.from_head) {
        let mut matcher = FoSubst::new();
        if match_into(&rule.from, term, sym_sorts, &mut matcher) {
            let rhs_inst = matcher.apply_term(&rule.to);
            if rhs_inst.is_ground() && rhs_inst != *term {
                return Some((matcher, rhs_inst));
            }
        }
    }
    if let FoTerm::App(_, args) = term {
        for (i, a) in args.iter().enumerate() {
            path.push(i);
            if let Some(hit) = find_alias_redex(a, rule, is_skolem, sym_sorts, path) {
                return Some(hit);
            }
            path.pop();
        }
    }
    None
}

/// Apply a safe non-recursive linear redefinition alias (`from -> to`) to a ground predicate
/// unit clause for at most `MAX_ALIAS_REWRITE_STEPS` single-redex `StepOrigin::Demodulation`
/// steps, enforcing `max_arena` and rolling back `arena` cleanly on abort/overflow.
fn rewrite_ground_unit_with_alias(
    u_cid: ClauseId,
    rule: &AliasRule,
    is_skolem: &[bool],
    max_arena: usize,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
) -> Option<ClauseId> {
    if rule.eq_cid == u_cid {
        return None;
    }
    let mark = arena.len();
    let mut cur = u_cid;
    let mut path = Vec::new();
    for _ in 0..MAX_ALIAS_REWRITE_STEPS {
        let step = {
            let cl = arena.get(cur);
            if cl.lits.len() != 1 {
                arena.truncate(mark);
                return None;
            }
            let lit = &cl.lits[0];
            let FoAtom::Pred(_, args) = &lit.atom else {
                break;
            };
            let mut found = None;
            for (arg_index, root_term) in args.iter().enumerate() {
                path.clear();
                if let Some((matcher, rhs_inst)) =
                    find_alias_redex(root_term, rule, is_skolem, sym_sorts, &mut path)
                {
                    if let Some(new_atom) = lit.atom.replace_at(arg_index, &path, &rhs_inst) {
                        let new_lit = FoLit {
                            positive: lit.positive,
                            atom: new_atom,
                        };
                        if new_lit.weight() > 64 {
                            arena.truncate(mark);
                            return None;
                        }
                        found = Some((arg_index, path.clone(), matcher, new_lit, cl.deriv_dist));
                        break;
                    }
                }
            }
            found
        };
        let Some((arg_index, pvec, matcher, new_lit, dist)) = step else {
            break;
        };
        if arena.len() >= max_arena {
            arena.truncate(mark);
            return None;
        }
        cur = arena.alloc(
            vec![new_lit],
            StepOrigin::Demodulation {
                eq_c: rule.eq_cid,
                lhs_to_rhs: rule.lhs_to_rhs,
                target_c: cur,
                target_lit: 0,
                arg_index,
                path: pvec,
                matcher,
            },
            0,
            dist,
        );
    }
    if cur == u_cid {
        None
    } else {
        Some(cur)
    }
}

pub(in crate::engines::superposition) fn resolve_horn_with_ground_units(
    rule_cid: ClauseId,
    unit_cids: &[ClauseId],
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
) -> Option<ClauseId> {
    let mark = arena.len();
    let mut cur = rule_cid;
    let mut tmp = Vec::new();
    for &u_cid in unit_cids {
        let Some(neg_pos) = arena.get(cur).lits.iter().position(|l| !l.positive) else {
            arena.truncate(mark);
            return None;
        };
        let cur_max_var = arena.get(cur).max_var();
        tmp.clear();
        let ok = binary_resolve_inferences(
            cur,
            &[neg_pos],
            cur_max_var,
            u_cid,
            &[0],
            sym_sorts,
            arena,
            0,
            &mut tmp,
        );
        if !ok || tmp.is_empty() {
            arena.truncate(mark);
            return None;
        }
        cur = tmp[0];
    }
    let final_cl = arena.get(cur);
    if final_cl.lits.len() == 1 && final_cl.lits[0].positive {
        Some(cur)
    } else {
        arena.truncate(mark);
        None
    }
}

/// Resolve a clause against ground unit clauses at explicit literal indices `(lit_idx, u_cid)`
/// in descending `lit_idx` order (so lower literal indices never shift), allowing a multi-literal
/// specialized result (`lits.len() >= 1`), enforcing `max_arena` and rolling back on failure.
pub(in crate::engines::superposition) fn resolve_clause_with_signed_units_partial(
    rule_cid: ClauseId,
    lit_units: &[(usize, ClauseId)],
    max_arena: usize,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
) -> Option<ClauseId> {
    let mark = arena.len();
    let mut ordered: Vec<(usize, ClauseId)> = lit_units.to_vec();
    ordered.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    let mut cur = rule_cid;
    let mut tmp = Vec::new();
    for (lit_idx, u_cid) in ordered {
        if arena.len() >= max_arena {
            arena.truncate(mark);
            return None;
        }
        let (cur_len, cur_max_var) = {
            let cl = arena.get(cur);
            (cl.lits.len(), cl.max_var())
        };
        if lit_idx >= cur_len {
            arena.truncate(mark);
            return None;
        }
        tmp.clear();
        let ok = binary_resolve_inferences(
            cur,
            &[lit_idx],
            cur_max_var,
            u_cid,
            &[0],
            sym_sorts,
            arena,
            0,
            &mut tmp,
        );
        if !ok || tmp.is_empty() {
            arena.truncate(mark);
            return None;
        }
        let next = tmp[0];
        if arena.get(next).lits.len() + 1 != cur_len {
            arena.truncate(mark);
            return None;
        }
        cur = next;
    }
    if !arena.get(cur).lits.is_empty() {
        Some(cur)
    } else {
        arena.truncate(mark);
        None
    }
}

/// Resolve a clause against ground unit clauses at explicit literal indices `(lit_idx, u_cid)`
/// in descending `lit_idx` order (so lower literal indices never shift), enforcing `max_arena`
/// and rolling back `arena` on any failure or unexpected polarity.
fn resolve_clause_with_signed_units(
    rule_cid: ClauseId,
    lit_units: &[(usize, ClauseId)],
    expected_pos: bool,
    max_arena: usize,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
) -> Option<ClauseId> {
    let mark = arena.len();
    let cur = resolve_clause_with_signed_units_partial(
        rule_cid, lit_units, max_arena, sym_sorts, arena,
    )?;
    let final_cl = arena.get(cur);
    if final_cl.lits.len() == 1 && final_cl.lits[0].positive == expected_pos {
        Some(cur)
    } else {
        arena.truncate(mark);
        None
    }
}

#[derive(Clone)]
struct SignedGuard {
    lit_idx: usize,
    /// Required polarity of the matching ground unit (`true` = `+P` discharges `¬P`;
    /// `false` = `¬P` discharges `+P`, e.g. Mizar `~v1_xboole_0(A) => ...`).
    req_pos: bool,
    pred: SymId,
    args: FoArgs,
}

#[allow(clippy::too_many_arguments)]
fn match_signed_guards_bt<F: FnMut(usize) -> bool>(
    guards: &[SignedGuard],
    order: &[usize],
    pos: usize,
    subst: &FoSubst,
    chosen: &mut Vec<(usize, ClauseId)>,
    units_by_signed_pred: &HashMap<(bool, SymId), Vec<(FoArgs, ClauseId)>>,
    sym_sorts: &[u16],
    steps: &mut usize,
    step_limit: usize,
    max_out: usize,
    meter: &mut SeedMeter<'_, F>,
    out: &mut Vec<(FoSubst, Vec<(usize, ClauseId)>)>,
) {
    if meter.exhausted || *steps >= step_limit || out.len() >= max_out {
        return;
    }
    if pos == order.len() {
        out.push((subst.clone(), chosen.clone()));
        return;
    }
    let g = &guards[order[pos]];
    let Some(bucket) = units_by_signed_pred.get(&(g.req_pos, g.pred)) else {
        return;
    };
    for (u_args, u_cid) in bucket {
        if *steps >= step_limit || out.len() >= max_out || !meter.tick() {
            break;
        }
        if u_args.len() != g.args.len() {
            continue;
        }
        *steps += 1;
        let mut s2 = subst.clone();
        let mut ok = true;
        for (pat, arg) in g.args.iter().zip(u_args.iter()) {
            if !match_into(pat, arg, sym_sorts, &mut s2) {
                ok = false;
                break;
            }
        }
        if ok {
            chosen.push((g.lit_idx, *u_cid));
            match_signed_guards_bt(
                guards,
                order,
                pos + 1,
                &s2,
                chosen,
                units_by_signed_pred,
                sym_sorts,
                steps,
                step_limit,
                max_out,
                meter,
                out,
            );
            chosen.pop();
        }
    }
}

/// Order guards with fewest candidate units first (breaking ties deterministically by index)
/// so multi-guard Horn rules (`redefinition_r2_funct_2`, `t16_partit_2`) fail fast or bind
/// variables immediately.
fn guard_match_order(
    guards: &[SignedGuard],
    units_by_signed_pred: &HashMap<(bool, SymId), Vec<(FoArgs, ClauseId)>>,
) -> Option<Vec<usize>> {
    let mut order: Vec<(usize, usize)> = Vec::with_capacity(guards.len());
    for (i, g) in guards.iter().enumerate() {
        let cnt = units_by_signed_pred
            .get(&(g.req_pos, g.pred))
            .map_or(0, Vec::len);
        if cnt == 0 {
            return None;
        }
        order.push((cnt, i));
    }
    order.sort_unstable_by_key(|&(cnt, i)| (cnt, i));
    Some(order.into_iter().map(|(_, i)| i).collect())
}

#[allow(clippy::too_many_arguments)]
pub(in crate::engines::superposition) fn seed_horn_guard_and_eq_units(
    input_cids: &[ClauseId],
    is_skolem: &[bool],
    deep: bool,
    max_arena: usize,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    mut charge: impl FnMut(usize) -> bool,
) -> Result<Vec<ClauseId>, ()> {
    let max_guard_units = if deep { MAX_SEED_GUARD_UNITS } else { 96 };
    let max_fwd_units = if deep { MAX_SEED_FWD_UNITS } else { 36 };
    let max_guard_eqs = MAX_SEED_GUARD_EQS;
    let max_pos_lits = if deep { 3 } else { 1 };
    let max_head_arity = if deep { 5 } else { 2 };
    let mut meter = SeedMeter::new(&mut charge);
    let mut subterm_set: BTreeSet<FoTerm> = BTreeSet::new();
    let mut signed_units: HashMap<(bool, SymId, FoArgs), ClauseId> = HashMap::new();
    let mut units_by_signed_pred: HashMap<(bool, SymId), Vec<(FoArgs, ClauseId)>> = HashMap::new();
    let mut carriers: HashMap<(SymId, usize), Vec<FoTerm>> = HashMap::new();
    let mut seen_derived_units: HashSet<(bool, SymId, FoArgs)> = HashSet::new();
    let mut neg_unit_preds: HashSet<SymId> = HashSet::new();
    let mut uncond_eq_defs_by_head: BTreeMap<SymId, Vec<(FoTerm, FoTerm)>> = BTreeMap::new();
    let mut alias_rules: Vec<AliasRule> = Vec::new();

    struct HornPredRule {
        cid: ClauseId,
        head_pos: bool,
        head_pred: SymId,
        head_args: FoArgs,
        /// Best compound argument position in `head_args` for `comp_pred_rules` (`usize::MAX` unused).
        comp_pos: usize,
        guards: Vec<SignedGuard>,
    }
    struct GuardedEqRule {
        cid: ClauseId,
        lhs: FoTerm,
        rhs: FoTerm,
        lhs_covers_all: bool,
        rhs_covers_all: bool,
        guards: Vec<SignedGuard>,
    }

    // Pass 0: collect all ground subterms, conjecture constants, signed ground units (`+P` and `¬P`),
    // and unconditional unit equations / non-recursive linear redefinition aliases.
    let mut input_ground_unit_cids: Vec<ClauseId> = Vec::new();
    let mut conj_consts: BTreeSet<FoTerm> = BTreeSet::new();
    fn collect_nullary_consts(term: &FoTerm, out: &mut BTreeSet<FoTerm>) {
        if out.len() >= 16 {
            return;
        }
        if let FoTerm::App(_, args) = term {
            if args.is_empty() {
                out.insert(term.clone());
            } else {
                for a in args {
                    collect_nullary_consts(a, out);
                }
            }
        }
    }
    for &cid in input_cids {
        if !meter.tick() {
            return Err(());
        }
        let cl = arena.get(cid);
        if deep && cl.deriv_dist == 0 && conj_consts.len() < 16 {
            for l in &cl.lits {
                match &l.atom {
                    FoAtom::Pred(_, args) => {
                        for a in args {
                            collect_nullary_consts(a, &mut conj_consts);
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        collect_nullary_consts(l, &mut conj_consts);
                        collect_nullary_consts(r, &mut conj_consts);
                    }
                }
            }
        }
        let all_ground = cl.lits.iter().all(|l| l.atom.is_ground());
        if all_ground && subterm_set.len() < MAX_SEED_GROUND_SUBTERMS {
            for l in &cl.lits {
                match &l.atom {
                    FoAtom::Pred(_, args) => {
                        for a in args {
                            collect_ground_subterms(a, &mut subterm_set);
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        collect_ground_subterms(l, &mut subterm_set);
                        collect_ground_subterms(r, &mut subterm_set);
                    }
                }
            }
        }
        if cl.lits.len() == 1 {
            let lit = &cl.lits[0];
            match &lit.atom {
                FoAtom::Pred(p, args) if args.iter().all(FoTerm::is_ground) => {
                    let key = (lit.positive, *p, args.clone());
                    if let std::collections::hash_map::Entry::Vacant(e) = signed_units.entry(key) {
                        e.insert(cid);
                        units_by_signed_pred
                            .entry((lit.positive, *p))
                            .or_default()
                            .push((args.clone(), cid));
                        if lit.positive {
                            for (pos, a) in args.iter().enumerate() {
                                let slot = carriers.entry((*p, pos)).or_default();
                                if slot.len() < 16 && !slot.contains(a) {
                                    slot.push(a.clone());
                                }
                            }
                        } else if args.len() == 1 {
                            neg_unit_preds.insert(*p);
                        }
                        input_ground_unit_cids.push(cid);
                    }
                }
                FoAtom::Eq(l, r) if lit.positive => {
                    if l != r && l.weight() <= 24 && r.weight() <= 32 {
                        let mut lv = BTreeSet::new();
                        let mut rv = BTreeSet::new();
                        l.collect_vars(&mut lv);
                        r.collect_vars(&mut rv);
                        let l_app = matches!(l, FoTerm::App(_, a) if !a.is_empty());
                        let r_app = matches!(r, FoTerm::App(_, a) if !a.is_empty());
                        if l_app && rv.is_subset(&lv) {
                            if let Some(lh) = l.head_sym() {
                                uncond_eq_defs_by_head
                                    .entry(lh)
                                    .or_default()
                                    .push((l.clone(), r.clone()));
                            }
                        }
                        if r_app && r.weight() <= 24 && l.weight() <= 32 && lv.is_subset(&rv) {
                            if let Some(rh) = r.head_sym() {
                                uncond_eq_defs_by_head
                                    .entry(rh)
                                    .or_default()
                                    .push((r.clone(), l.clone()));
                            }
                        }
                        // Strictly non-recursive, variable-linear compact redefinition alias
                        // (e.g. `k1_bvfunc_2(A) = k1_partit1(A)`): expose rewritten ground typing
                        // units in each safe direction for guard matching without any looping!
                        if deep
                            && l_app
                            && r_app
                            && l.weight() <= 16
                            && r.weight() <= 16
                            && lv == rv
                            && l.head_sym() != r.head_sym()
                            && alias_rules.len() < 32
                        {
                            if let Some(lh) = l.head_sym() {
                                if is_safe_linear_alias(lh, l, r) {
                                    alias_rules.push(AliasRule {
                                        eq_cid: cid,
                                        lhs_to_rhs: true,
                                        from_head: lh,
                                        from: l.clone(),
                                        to: r.clone(),
                                    });
                                }
                            }
                            if let Some(rh) = r.head_sym() {
                                if is_safe_linear_alias(rh, r, l) {
                                    alias_rules.push(AliasRule {
                                        eq_cid: cid,
                                        lhs_to_rhs: false,
                                        from_head: rh,
                                        from: r.clone(),
                                        to: l.clone(),
                                    });
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    if signed_units.is_empty() || subterm_set.is_empty() {
        return Ok(Vec::new());
    }

    // Bounded non-recursive linear redefinition-alias demodulation of ground input units
    // (e.g. `m1_subset_1(C, k1_zfmisc_1(k1_bvfunc_2(A)))` -> `m1_subset_1(C, k1_zfmisc_1(k1_partit1(A)))`),
    // truncating `arena` whenever a rewritten unit already exists.
    if !alias_rules.is_empty() && arena.len() < max_arena {
        let mut alias_demods = 0usize;
        let mut alias_attempts = 0usize;
        'alias: for &u_cid in &input_ground_unit_cids {
            for rule in &alias_rules {
                if alias_demods >= MAX_SEED_ALIAS_DEMODS
                    || alias_attempts >= MAX_SEED_ALIAS_ATTEMPTS
                    || arena.len() >= max_arena
                {
                    break 'alias;
                }
                if !meter.tick() {
                    return Err(());
                }
                alias_attempts += 1;
                let mark = arena.len();
                let Some(next) = rewrite_ground_unit_with_alias(
                    u_cid, rule, is_skolem, max_arena, sym_sorts, arena,
                ) else {
                    continue;
                };
                let (pos, pred, args) = {
                    let cl = arena.get(next);
                    if cl.lits.len() != 1 {
                        arena.truncate(mark);
                        continue;
                    }
                    let lit = &cl.lits[0];
                    let FoAtom::Pred(p, args) = &lit.atom else {
                        arena.truncate(mark);
                        continue;
                    };
                    if !args.iter().all(FoTerm::is_ground) {
                        arena.truncate(mark);
                        continue;
                    }
                    (lit.positive, *p, args.clone())
                };
                let key = (pos, pred, args.clone());
                if let std::collections::hash_map::Entry::Vacant(e) = signed_units.entry(key) {
                    e.insert(next);
                    if pos {
                        for (p_idx, a) in args.iter().enumerate() {
                            let slot = carriers.entry((pred, p_idx)).or_default();
                            if slot.len() < 16 && !slot.contains(a) {
                                slot.push(a.clone());
                            }
                        }
                    }
                    units_by_signed_pred
                        .entry((pos, pred))
                        .or_default()
                        .push((args.clone(), next));
                    for a in &args {
                        if subterm_set.len() < MAX_SEED_GROUND_SUBTERMS {
                            collect_ground_subterms(a, &mut subterm_set);
                        }
                    }
                    alias_demods += 1;
                } else {
                    arena.truncate(mark);
                }
            }
        }
    }

    // Pass 1: extract signed-guard Horn predicate rules (`comp_pred_rules`, `fwd_pred_rules`)
    // and guarded equality rules (`eq_rules`, `fwd_eq_rules`).
    let mut comp_pred_rules: Vec<HornPredRule> = Vec::new();
    let mut fwd_pred_rules: Vec<HornPredRule> = Vec::new();
    let mut eq_rules: Vec<GuardedEqRule> = Vec::new();
    let mut fwd_eq_rules: Vec<GuardedEqRule> = Vec::new();

    for &cid in input_cids {
        if !meter.tick() {
            return Err(());
        }
        let cl = arena.get(cid);
        if !(2..=14).contains(&cl.lits.len()) {
            continue;
        }
        let mut pos_indices: Vec<usize> = Vec::new();
        let mut all_valid_atoms = true;
        let mut eq_pos_idx: Option<usize> = None;
        for (i, l) in cl.lits.iter().enumerate() {
            match &l.atom {
                FoAtom::Pred(_, _) => {
                    if l.positive {
                        pos_indices.push(i);
                    }
                }
                FoAtom::Eq(_, _) if l.positive && eq_pos_idx.is_none() => {
                    eq_pos_idx = Some(i);
                    pos_indices.push(i);
                }
                FoAtom::Eq(_, _) => {
                    all_valid_atoms = false;
                    break;
                }
            }
        }
        if !all_valid_atoms || pos_indices.is_empty() || pos_indices.len() > max_pos_lits {
            continue;
        }

        // Case 1: positive head (`head_idx ∈ pos_indices`), where every OTHER positive literal
        // is a predicate with a known negative ground unit (`neg_unit_preds`, e.g. `~v1_xboole_0`).
        for &head_idx in &pos_indices {
            if let Some(eq_i) = eq_pos_idx {
                if head_idx != eq_i {
                    continue;
                }
            }
            let mut guards: Vec<SignedGuard> = Vec::with_capacity(cl.lits.len() - 1);
            let mut guards_ok = true;
            let mut pos_guard_cnt = 0usize;
            for (i, l) in cl.lits.iter().enumerate() {
                if i == head_idx {
                    continue;
                }
                let FoAtom::Pred(gp, gargs) = &l.atom else {
                    guards_ok = false;
                    break;
                };
                if l.positive {
                    if !neg_unit_preds.contains(gp) {
                        guards_ok = false;
                        break;
                    }
                    pos_guard_cnt += 1;
                }
                guards.push(SignedGuard {
                    lit_idx: i,
                    req_pos: !l.positive,
                    pred: *gp,
                    args: gargs.clone(),
                });
            }
            if !guards_ok || guards.is_empty() {
                continue;
            }
            let mut guard_vars: BTreeSet<VarId> = BTreeSet::new();
            for g in &guards {
                for a in &g.args {
                    a.collect_vars(&mut guard_vars);
                }
            }
            if guard_vars.is_empty() {
                continue;
            }
            match &cl.lits[head_idx].atom {
                FoAtom::Pred(hp, hargs) if (1..=max_head_arity).contains(&hargs.len()) => {
                    let mut h_vars: BTreeSet<VarId> = BTreeSet::new();
                    for a in hargs {
                        a.collect_vars(&mut h_vars);
                    }
                    let cov0 = if hargs.len() == 2
                        && matches!(&hargs[0], FoTerm::App(_, sub) if !sub.is_empty())
                        && guard_vars.is_subset(&h_vars)
                    {
                        let mut av = BTreeSet::new();
                        hargs[0].collect_vars(&mut av);
                        av.intersection(&guard_vars).count()
                    } else {
                        0
                    };
                    let best_comp = if cov0 > 0 {
                        // For binary membership/typing predicates `in(op(x), carrier(R))`,
                        // prefer the element position (0) over the carrier position (1) when
                        // arg 0 covers at least one guard variable so compound carriers like
                        // `Poly(R)` match via `carriers` rather than leaving element vars unbound.
                        Some((0usize, cov0, hargs[0].weight()))
                    } else {
                        hargs
                            .iter()
                            .enumerate()
                            .filter_map(|(pos, a)| {
                                if !matches!(a, FoTerm::App(_, sub) if !sub.is_empty()) {
                                    return None;
                                }
                                let mut av = BTreeSet::new();
                                a.collect_vars(&mut av);
                                let cov = av.intersection(&guard_vars).count();
                                Some((pos, cov, a.weight()))
                            })
                            .max_by_key(|&(pos, cov, w)| (cov, w, std::cmp::Reverse(pos)))
                    };

                    if let Some((comp_pos, cov, _)) = best_comp {
                        if guard_vars.is_subset(&h_vars)
                            || (deep && cov > 0 && hargs.len() <= 4 && guards.len() <= 10)
                        {
                            comp_pred_rules.push(HornPredRule {
                                cid,
                                head_pos: true,
                                head_pred: *hp,
                                head_args: hargs.clone(),
                                comp_pos,
                                guards: guards.clone(),
                            });
                        }
                    }
                    let has_compound = best_comp.is_some();
                    let head_has_skolem = hargs.iter().any(|a| term_contains_skolem(a, is_skolem));
                    if !head_has_skolem
                        && guards.len() <= 3
                        && pos_guard_cnt <= 1
                        && h_vars.is_subset(&guard_vars)
                        && (!has_compound
                            || !guard_vars.is_subset(&h_vars)
                            || guards.len() == 1)
                    {
                        fwd_pred_rules.push(HornPredRule {
                            cid,
                            head_pos: true,
                            head_pred: *hp,
                            head_args: hargs.clone(),
                            comp_pos: usize::MAX,
                            guards,
                        });
                    }
                }
                FoAtom::Eq(lhs, rhs) => {
                    let mut l_vars: BTreeSet<VarId> = BTreeSet::new();
                    let mut r_vars: BTreeSet<VarId> = BTreeSet::new();
                    lhs.collect_vars(&mut l_vars);
                    rhs.collect_vars(&mut r_vars);
                    let lhs_covers_all = matches!(lhs, FoTerm::App(_, a) if !a.is_empty())
                        && guard_vars.is_subset(&l_vars)
                        && r_vars.is_subset(&l_vars);
                    let rhs_covers_all = matches!(rhs, FoTerm::App(_, a) if !a.is_empty())
                        && guard_vars.is_subset(&r_vars)
                        && l_vars.is_subset(&r_vars);
                    if lhs_covers_all || rhs_covers_all {
                        eq_rules.push(GuardedEqRule {
                            cid,
                            lhs: lhs.clone(),
                            rhs: rhs.clone(),
                            lhs_covers_all,
                            rhs_covers_all,
                            guards,
                        });
                    } else if deep
                        && lhs != rhs
                        && lhs.weight() <= 6
                        && rhs.weight() <= 6
                        && l_vars.is_subset(&guard_vars)
                        && r_vars.is_subset(&guard_vars)
                        && guards.len() <= 10
                        && guards.iter().any(|g| g.req_pos)
                    {
                        fwd_eq_rules.push(GuardedEqRule {
                            cid,
                            lhs: lhs.clone(),
                            rhs: rhs.clone(),
                            lhs_covers_all: false,
                            rhs_covers_all: false,
                            guards,
                        });
                    }
                }
                _ => {}
            }
        }

        // Case 2: negative cluster rule deriving a new negative ground unit in `neg_unit_preds`
        // (e.g. Mizar `cc1_eqrel_1`: `~v1_xboole_0(A) & m1_eqrel_1(B, A) => ~v1_xboole_0(B)`).
        if deep
            && pos_indices.len() == 1
            && eq_pos_idx.is_none()
            && cl.lits.len() <= 4
            && !neg_unit_preds.is_empty()
            && cl.deriv_dist > 0
        {
            if let FoAtom::Pred(pp, _) = &cl.lits[pos_indices[0]].atom {
                if neg_unit_preds.contains(pp) {
                    for (head_idx, l) in cl.lits.iter().enumerate() {
                        if l.positive {
                            continue;
                        }
                        let FoAtom::Pred(hp, hargs) = &l.atom else {
                            continue;
                        };
                        if !neg_unit_preds.contains(hp)
                            || !(1..=3).contains(&hargs.len())
                            || hargs.iter().any(|a| term_contains_skolem(a, is_skolem))
                        {
                            continue;
                        }
                        let mut guards = Vec::with_capacity(cl.lits.len() - 1);
                        let mut guard_vars = BTreeSet::new();
                        let mut ok = true;
                        for (i, gl) in cl.lits.iter().enumerate() {
                            if i == head_idx {
                                continue;
                            }
                            let FoAtom::Pred(gp, gargs) = &gl.atom else {
                                ok = false;
                                break;
                            };
                            for a in gargs {
                                a.collect_vars(&mut guard_vars);
                            }
                            guards.push(SignedGuard {
                                lit_idx: i,
                                req_pos: !gl.positive,
                                pred: *gp,
                                args: gargs.clone(),
                            });
                        }
                        if !ok || guard_vars.is_empty() {
                            continue;
                        }
                        let mut h_vars = BTreeSet::new();
                        for a in hargs {
                            a.collect_vars(&mut h_vars);
                        }
                        if h_vars.is_subset(&guard_vars) {
                            fwd_pred_rules.push(HornPredRule {
                                cid,
                                head_pos: false,
                                head_pred: *hp,
                                head_args: hargs.clone(),
                                comp_pos: usize::MAX,
                                guards,
                            });
                        }
                    }
                }
            }
        }
    }

    if comp_pred_rules.is_empty()
        && fwd_pred_rules.is_empty()
        && eq_rules.is_empty()
        && fwd_eq_rules.is_empty()
    {
        return Ok(Vec::new());
    }

    // Pre-unfold unconditional definitional equalities (e.g. `conj(G, g, x) = mul(...)`) into
    // `subterm_set` so Phase 1 & Phase 2 see intermediate algebra subterms up front!
    if !uncond_eq_defs_by_head.is_empty() {
        for _ in 0..2 {
            let before = subterm_set.len();
            let snapshot: Vec<FoTerm> = subterm_set
                .iter()
                .filter(|t| matches!(t, FoTerm::App(_, a) if !a.is_empty()))
                .cloned()
                .collect();
            for t in &snapshot {
                if subterm_set.len() >= MAX_SEED_GROUND_SUBTERMS {
                    break;
                }
                if !meter.tick() {
                    return Err(());
                }
                let Some(th) = t.head_sym() else {
                    continue;
                };
                let Some(defs_for_head) = uncond_eq_defs_by_head.get(&th) else {
                    continue;
                };
                for (pat, rhs) in defs_for_head {
                    if subterm_set.len() >= MAX_SEED_GROUND_SUBTERMS {
                        break;
                    }
                    if !meter.tick() {
                        return Err(());
                    }
                    let mut subst = FoSubst::new();
                    if match_into(pat, t, sym_sorts, &mut subst) {
                        let unfolded = subst.apply_term(rhs);
                        if unfolded.is_ground() && unfolded.weight() <= 40 {
                            collect_ground_subterms(&unfolded, &mut subterm_set);
                        }
                    }
                }
            }
            if subterm_set.len() == before || subterm_set.len() >= MAX_SEED_GROUND_SUBTERMS {
                break;
            }
        }
    }

    let mut seeded: Vec<ClauseId> = Vec::new();
    let mut fwd_seeded = 0usize;
    let mut eq_seeded = 0usize;
    let mut fwd_eq_seeded = 0usize;
    let mut seen_eqs: HashSet<(FoTerm, FoTerm)> = HashSet::new();

    // Phase 0 (extended Tier-2/3 seeding): Fast 8-hop pure unary-guard hierarchy/cluster closure
    // over `conj_consts` (`±P_1(X) | ... | ±P_k(X) | ±Q(X)`, e.g. Mizar `dt_l*` / `cc*` chains
    // `l6 -> l5 -> l4 -> l3 -> l2 -> l1` and `v4 -> v3 & v6 -> v1`) BEFORE Phase 1/2/3 so
    // transitive structure attributes are immediately available without starving `max_fwd_units`.
    if deep && !conj_consts.is_empty() && arena.len() < max_arena {
        struct UnaryClusterRule {
            cid: ClauseId,
            var: VarId,
            head_pos: bool,
            head_pred: SymId,
            guards: Vec<(usize, bool, SymId)>, // (lit_idx, req_pos, pred)
        }
        let mut u_rules: Vec<UnaryClusterRule> = Vec::new();
        for &cid in input_cids {
            if !meter.tick() {
                return Err(());
            }
            let cl = arena.get(cid);
            if cl.deriv_dist == 0 || !(2..=6).contains(&cl.lits.len()) {
                continue;
            }
            let mut single_var: Option<VarId> = None;
            let mut all_unary = true;
            let mut lits_info: Vec<(usize, bool, SymId)> = Vec::with_capacity(cl.lits.len());
            for (li, lit) in cl.lits.iter().enumerate() {
                let FoAtom::Pred(p, args) = &lit.atom else {
                    all_unary = false;
                    break;
                };
                if args.len() != 1 {
                    all_unary = false;
                    break;
                }
                let FoTerm::Var(v) = args[0] else {
                    all_unary = false;
                    break;
                };
                match single_var {
                    None => single_var = Some(v),
                    Some(prev) if prev == v => {}
                    Some(_) => {
                        all_unary = false;
                        break;
                    }
                }
                lits_info.push((li, lit.positive, *p));
            }
            if !all_unary {
                continue;
            }
            let Some(var) = single_var else { continue };
            for (hi, &(_, h_pos, h_pred)) in lits_info.iter().enumerate() {
                if !h_pos && !neg_unit_preds.contains(&h_pred) {
                    continue;
                }
                let mut guards = Vec::with_capacity(lits_info.len() - 1);
                let mut ok = true;
                for (gi, &(g_li, g_pos, g_pred)) in lits_info.iter().enumerate() {
                    if gi == hi {
                        continue;
                    }
                    if g_pos && !neg_unit_preds.contains(&g_pred) {
                        ok = false;
                        break;
                    }
                    guards.push((g_li, !g_pos, g_pred));
                }
                if ok && !guards.is_empty() {
                    u_rules.push(UnaryClusterRule {
                        cid,
                        var,
                        head_pos: h_pos,
                        head_pred: h_pred,
                        guards,
                    });
                }
            }
        }
        if !u_rules.is_empty() {
            let conj_list: Vec<(FoTerm, u16)> = conj_consts
                .iter()
                .map(|t| (t.clone(), super::super::term::term_sort(t, sym_sorts)))
                .collect();
            let mut unary_emitted = 0usize;
            for _hop in 0..8 {
                let mut added_hop = 0usize;
                for rule in &u_rules {
                    if unary_emitted >= MAX_SEED_UNARY_UNITS || arena.len() >= max_arena {
                        break;
                    }
                    if !meter.tick() {
                        return Err(());
                    }
                    for (c_term, c_sort) in &conj_list {
                        if unary_emitted >= MAX_SEED_UNARY_UNITS || arena.len() >= max_arena {
                            break;
                        }
                        if *c_sort != rule.var.sort() {
                            continue;
                        }
                        let c_args = FoArgs::one(c_term.clone());
                        let h_key = (rule.head_pos, rule.head_pred, c_args.clone());
                        if signed_units.contains_key(&h_key) {
                            continue;
                        }
                        let mut lit_units = Vec::with_capacity(rule.guards.len());
                        let mut all_ok = true;
                        for &(g_li, req_pos, g_pred) in &rule.guards {
                            if let Some(&ucid) = signed_units.get(&(req_pos, g_pred, c_args.clone())) {
                                lit_units.push((g_li, ucid));
                            } else {
                                all_ok = false;
                                break;
                            }
                        }
                        if !all_ok {
                            continue;
                        }
                        let mark = arena.len();
                        if let Some(derived_cid) = resolve_clause_with_signed_units(
                            rule.cid,
                            &lit_units,
                            rule.head_pos,
                            max_arena,
                            sym_sorts,
                            arena,
                        ) {
                            let valid = {
                                let cl = arena.get(derived_cid);
                                cl.lits.len() == 1
                                    && cl.lits[0].positive == rule.head_pos
                                    && matches!(&cl.lits[0].atom, FoAtom::Pred(p, a) if *p == rule.head_pred && *a == c_args)
                            };
                            if valid && seen_derived_units.insert(h_key.clone()) {
                                signed_units.insert(h_key, derived_cid);
                                units_by_signed_pred
                                    .entry((rule.head_pos, rule.head_pred))
                                    .or_default()
                                    .push((c_args, derived_cid));
                                if rule.head_pos {
                                    let slot = carriers.entry((rule.head_pred, 0)).or_default();
                                    if slot.len() < 16 && !slot.contains(c_term) {
                                        slot.push(c_term.clone());
                                    }
                                }
                                seeded.push(derived_cid);
                                unary_emitted += 1;
                                added_hop += 1;
                            } else {
                                arena.truncate(mark);
                            }
                        }
                    }
                }
                if added_hop == 0 || unary_emitted >= MAX_SEED_UNARY_UNITS || arena.len() >= max_arena {
                    break;
                }
            }
        }
    }

    // Commit a derived predicate unit ONLY if its actual resolved literal is novel (avoiding
    // duplicate non-ground units), indexing into `signed_units` strictly when ground.
    let commit_pred_unit =
        |derived_cid: ClauseId,
         mark: usize,
         expand_subterms: bool,
         arena: &mut ClauseArena,
         signed_units: &mut HashMap<(bool, SymId, FoArgs), ClauseId>,
         units_by_signed_pred: &mut HashMap<(bool, SymId), Vec<(FoArgs, ClauseId)>>,
         carriers: &mut HashMap<(SymId, usize), Vec<FoTerm>>,
         seen_derived_units: &mut HashSet<(bool, SymId, FoArgs)>,
         subterm_set: &mut BTreeSet<FoTerm>,
         seeded: &mut Vec<ClauseId>|
         -> bool {
            let actual = {
                let cl = arena.get(derived_cid);
                if cl.lits.len() != 1 {
                    None
                } else if let FoAtom::Pred(ap, aargs) = &cl.lits[0].atom {
                    Some((cl.lits[0].positive, *ap, aargs.clone()))
                } else {
                    None
                }
            };
            let Some((apos, ap, aargs)) = actual else {
                arena.truncate(mark);
                return false;
            };
            let is_ground = aargs.iter().all(FoTerm::is_ground);
            let actual_key = (apos, ap, aargs.clone());
            if (is_ground && signed_units.contains_key(&actual_key))
                || !seen_derived_units.insert(actual_key.clone())
            {
                arena.truncate(mark);
                return false;
            }
            if is_ground {
                if apos {
                    for (pos, a) in aargs.iter().enumerate() {
                        let slot = carriers.entry((ap, pos)).or_default();
                        if slot.len() < 16 && !slot.contains(a) {
                            slot.push(a.clone());
                        }
                    }
                }
                if expand_subterms {
                    for a in &aargs {
                        if subterm_set.len() < MAX_SEED_GROUND_SUBTERMS && a.weight() <= 40 {
                            collect_ground_subterms(a, subterm_set);
                        }
                    }
                }
                units_by_signed_pred
                    .entry((apos, ap))
                    .or_default()
                    .push((aargs, derived_cid));
                signed_units.insert(actual_key, derived_cid);
            }
            seeded.push(derived_cid);
            true
        };

    // Commit a derived equality unit ONLY if its actual resolved equation is novel & non-reflexive.
    let commit_eq_unit = |derived_cid: ClauseId,
                          mark: usize,
                          expand_subterms: bool,
                          arena: &mut ClauseArena,
                          seen_eqs: &mut HashSet<(FoTerm, FoTerm)>,
                          subterm_set: &mut BTreeSet<FoTerm>,
                          seeded: &mut Vec<ClauseId>|
     -> bool {
        let actual = {
            let cl = arena.get(derived_cid);
            if cl.lits.len() == 1 && cl.lits[0].positive {
                if let FoAtom::Eq(al, ar) = &cl.lits[0].atom {
                    Some((al.clone(), ar.clone()))
                } else {
                    None
                }
            } else {
                None
            }
        };
        let Some((al, ar)) = actual else {
            arena.truncate(mark);
            return false;
        };
        if al == ar {
            arena.truncate(mark);
            return false;
        }
        let actual_pair = if al <= ar {
            (al.clone(), ar.clone())
        } else {
            (ar.clone(), al.clone())
        };
        if !seen_eqs.insert(actual_pair) {
            arena.truncate(mark);
            return false;
        }
        if expand_subterms
            && subterm_set.len() < MAX_SEED_GROUND_SUBTERMS
            && al.is_ground()
            && ar.is_ground()
            && al.weight() <= 40
            && ar.weight() <= 40
        {
            collect_ground_subterms(&al, subterm_set);
            collect_ground_subterms(&ar, subterm_set);
        }
        seeded.push(derived_cid);
        true
    };

    for outer_round in 0..2 {
        if arena.len() >= max_arena {
            break;
        }
        let subterms_before_round = subterm_set.len();
        let mut compound_subterms: Vec<FoTerm> = subterm_set
            .iter()
            .filter(|t| matches!(t, FoTerm::App(_, a) if !a.is_empty()))
            .cloned()
            .collect();
        compound_subterms.sort_by(|a, b| (a.weight(), a).cmp(&(b.weight(), b)));
        let mut subterms_by_head: HashMap<SymId, Vec<FoTerm>> = HashMap::new();
        for t in &compound_subterms {
            if let Some(h) = t.head_sym() {
                subterms_by_head.entry(h).or_default().push(t.clone());
            }
        }

        // Phase 1: Forward class-hierarchy/cluster closure + bottom-up compound guard closure.
        if !fwd_pred_rules.is_empty() || !comp_pred_rules.is_empty() {
            let mut chosen_buf: Vec<(usize, ClauseId)> = Vec::with_capacity(8);
            let mut fwd_matches: Vec<(FoSubst, Vec<(usize, ClauseId)>)> = Vec::new();
            for _round in 0..6 {
                let mut added_this_round = 0usize;

                // 1a. Forward guard-driven Horn predicate rules (class hierarchy, clusters, subgroup, id(G)).
                for rule in &fwd_pred_rules {
                    if seeded.len() >= max_guard_units
                        || fwd_seeded >= max_fwd_units
                        || arena.len() >= max_arena
                    {
                        break;
                    }
                    if !meter.tick() {
                        return Err(());
                    }
                    let order: Vec<usize> = if deep {
                        let Some(o) = guard_match_order(&rule.guards, &units_by_signed_pred) else {
                            continue;
                        };
                        o
                    } else {
                        if guard_match_order(&rule.guards, &units_by_signed_pred).is_none() {
                            continue;
                        }
                        (0..rule.guards.len()).collect()
                    };
                    fwd_matches.clear();
                    chosen_buf.clear();
                    let mut steps = 0usize;
                    match_signed_guards_bt(
                        &rule.guards,
                        &order,
                        0,
                        &FoSubst::new(),
                        &mut chosen_buf,
                        &units_by_signed_pred,
                        sym_sorts,
                        &mut steps,
                        MAX_FWD_GUARD_STEPS_PER_RULE,
                        32,
                        &mut meter,
                        &mut fwd_matches,
                    );
                    if meter.exhausted {
                        return Err(());
                    }
                    for (subst, lit_units) in &fwd_matches {
                        if seeded.len() >= max_guard_units
                            || fwd_seeded >= max_fwd_units
                            || arena.len() >= max_arena
                        {
                            break;
                        }
                        let target_args: FoArgs =
                            rule.head_args.iter().map(|a| subst.apply_term(a)).collect();
                        if !target_args.is_ground() {
                            continue;
                        }
                        let key = (rule.head_pos, rule.head_pred, target_args);
                        if signed_units.contains_key(&key) {
                            continue;
                        }
                        let args_ok = if rule.guards.len() == 1 {
                            key.2.iter().all(|a| {
                                !matches!(a, FoTerm::App(_, sub) if !sub.is_empty())
                                    || subterm_set.contains(a)
                                    || a.weight() <= 4
                            })
                        } else {
                            key.2.iter().all(|a| {
                                !matches!(a, FoTerm::App(_, sub) if !sub.is_empty())
                                    || subterm_set.contains(a)
                            })
                        };
                        if !args_ok {
                            continue;
                        }
                        let mark = arena.len();
                        if let Some(derived_cid) = resolve_clause_with_signed_units(
                            rule.cid,
                            lit_units,
                            rule.head_pos,
                            max_arena,
                            sym_sorts,
                            arena,
                        ) {
                            if commit_pred_unit(
                                derived_cid,
                                mark,
                                true,
                                arena,
                                &mut signed_units,
                                &mut units_by_signed_pred,
                                &mut carriers,
                                &mut seen_derived_units,
                                &mut subterm_set,
                                &mut seeded,
                            ) {
                                fwd_seeded += 1;
                                added_this_round += 1;
                            }
                        }
                    }
                }

                // 1b. Backward compound-head Horn guard closure over head-indexed `compound_subterms`.
                for rule in &comp_pred_rules {
                    if seeded.len() >= max_guard_units || arena.len() >= max_arena {
                        break;
                    }
                    if !meter.tick() {
                        return Err(());
                    }
                    let Some(pat_head) = rule.head_args[rule.comp_pos].head_sym() else {
                        continue;
                    };
                    let Some(cands) = subterms_by_head.get(&pat_head) else {
                        continue;
                    };
                    let Some(guard_order) = guard_match_order(&rule.guards, &units_by_signed_pred)
                    else {
                        continue;
                    };
                    for t in cands {
                        if seeded.len() >= max_guard_units || arena.len() >= max_arena {
                            break;
                        }
                        if !meter.tick() {
                            return Err(());
                        }
                        let mut base_subst = FoSubst::new();
                        if !match_into(&rule.head_args[rule.comp_pos], t, sym_sorts, &mut base_subst)
                        {
                            continue;
                        }
                        let all_guards_ground = rule
                            .guards
                            .iter()
                            .all(|g| g.args.iter().all(|a| base_subst.apply_term(a).is_ground()));
                        let all_head_ground = rule
                            .head_args
                            .iter()
                            .all(|a| base_subst.apply_term(a).is_ground());

                        if all_guards_ground && all_head_ground {
                            let target_args: FoArgs = rule
                                .head_args
                                .iter()
                                .map(|a| base_subst.apply_term(a))
                                .collect();
                            let key = (rule.head_pos, rule.head_pred, target_args);
                            if signed_units.contains_key(&key) {
                                continue;
                            }
                            let mut lit_units: Vec<(usize, ClauseId)> =
                                Vec::with_capacity(rule.guards.len());
                            let mut ok = true;
                            for g in &rule.guards {
                                let g_args: FoArgs =
                                    g.args.iter().map(|a| base_subst.apply_term(a)).collect();
                                if let Some(&uc) = signed_units.get(&(g.req_pos, g.pred, g_args)) {
                                    lit_units.push((g.lit_idx, uc));
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if !ok {
                                continue;
                            }
                            let mark = arena.len();
                            if let Some(derived_cid) = resolve_clause_with_signed_units(
                                rule.cid,
                                &lit_units,
                                rule.head_pos,
                                max_arena,
                                sym_sorts,
                                arena,
                            ) {
                                if commit_pred_unit(
                                    derived_cid,
                                    mark,
                                    deep,
                                    arena,
                                    &mut signed_units,
                                    &mut units_by_signed_pred,
                                    &mut carriers,
                                    &mut seen_derived_units,
                                    &mut subterm_set,
                                    &mut seeded,
                                ) {
                                    added_this_round += 1;
                                }
                            }
                        } else if rule.head_pos && rule.head_args.len() == 2 {
                            // Fast carrier-indexed path for binary membership/typing predicates
                            // (e.g. `in(mul(p, q), R)`): avoids `match_signed_guards_bt` step
                            // caps when many ground elements share a small set of carriers.
                            let other_pos = 1 - rule.comp_pos;
                            let other_cands: Vec<FoTerm> = carriers
                                .get(&(rule.head_pred, other_pos))
                                .cloned()
                                .unwrap_or_default();
                            let mut tried_carrier = false;
                            for c in &other_cands {
                                if seeded.len() >= max_guard_units || arena.len() >= max_arena {
                                    break;
                                }
                                if !meter.tick() {
                                    return Err(());
                                }
                                let mut s2 = base_subst.clone();
                                if !match_into(&rule.head_args[other_pos], c, sym_sorts, &mut s2) {
                                    continue;
                                }
                                let target_args: FoArgs =
                                    rule.head_args.iter().map(|a| s2.apply_term(a)).collect();
                                if !target_args.is_ground() {
                                    continue;
                                }
                                let all_g_ground = rule
                                    .guards
                                    .iter()
                                    .all(|g| g.args.iter().all(|a| s2.apply_term(a).is_ground()));
                                if !all_g_ground {
                                    continue;
                                }
                                tried_carrier = true;
                                let key = (rule.head_pos, rule.head_pred, target_args);
                                if signed_units.contains_key(&key) {
                                    continue;
                                }
                                let mut lit_units: Vec<(usize, ClauseId)> =
                                    Vec::with_capacity(rule.guards.len());
                                let mut ok = true;
                                for g in &rule.guards {
                                    let g_args: FoArgs =
                                        g.args.iter().map(|a| s2.apply_term(a)).collect();
                                    if let Some(&uc) = signed_units.get(&(g.req_pos, g.pred, g_args))
                                    {
                                        lit_units.push((g.lit_idx, uc));
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                }
                                if !ok {
                                    continue;
                                }
                                let mark = arena.len();
                                if let Some(derived_cid) = resolve_clause_with_signed_units(
                                    rule.cid,
                                    &lit_units,
                                    rule.head_pos,
                                    max_arena,
                                    sym_sorts,
                                    arena,
                                ) {
                                    if commit_pred_unit(
                                        derived_cid,
                                        mark,
                                        deep,
                                        arena,
                                        &mut signed_units,
                                        &mut units_by_signed_pred,
                                        &mut carriers,
                                        &mut seen_derived_units,
                                        &mut subterm_set,
                                        &mut seeded,
                                    ) {
                                        added_this_round += 1;
                                    }
                                }
                            }
                            if deep && !tried_carrier {
                                fwd_matches.clear();
                                chosen_buf.clear();
                                let mut steps = 0usize;
                                match_signed_guards_bt(
                                    &rule.guards,
                                    &guard_order,
                                    0,
                                    &base_subst,
                                    &mut chosen_buf,
                                    &units_by_signed_pred,
                                    sym_sorts,
                                    &mut steps,
                                    32,
                                    8,
                                    &mut meter,
                                    &mut fwd_matches,
                                );
                                if meter.exhausted {
                                    return Err(());
                                }
                                for (subst, lit_units) in &fwd_matches {
                                    if seeded.len() >= max_guard_units || arena.len() >= max_arena {
                                        break;
                                    }
                                    let target_args: FoArgs = rule
                                        .head_args
                                        .iter()
                                        .map(|a| subst.apply_term(a))
                                        .collect();
                                    if !target_args.is_ground() {
                                        continue;
                                    }
                                    let key = (rule.head_pos, rule.head_pred, target_args);
                                    if signed_units.contains_key(&key) {
                                        continue;
                                    }
                                    let mark = arena.len();
                                    if let Some(derived_cid) = resolve_clause_with_signed_units(
                                        rule.cid,
                                        lit_units,
                                        rule.head_pos,
                                        max_arena,
                                        sym_sorts,
                                        arena,
                                    ) {
                                        if commit_pred_unit(
                                            derived_cid,
                                            mark,
                                            deep,
                                            arena,
                                            &mut signed_units,
                                            &mut units_by_signed_pred,
                                            &mut carriers,
                                            &mut seen_derived_units,
                                            &mut subterm_set,
                                            &mut seeded,
                                        ) {
                                            added_this_round += 1;
                                        }
                                    }
                                }
                            }
                        } else if deep {
                            fwd_matches.clear();
                            chosen_buf.clear();
                            let mut steps = 0usize;
                            match_signed_guards_bt(
                                &rule.guards,
                                &guard_order,
                                0,
                                &base_subst,
                                &mut chosen_buf,
                                &units_by_signed_pred,
                                sym_sorts,
                                &mut steps,
                                32,
                                8,
                                &mut meter,
                                &mut fwd_matches,
                            );
                            if meter.exhausted {
                                return Err(());
                            }
                            for (subst, lit_units) in &fwd_matches {
                                if seeded.len() >= max_guard_units || arena.len() >= max_arena {
                                    break;
                                }
                                let target_args: FoArgs = rule
                                    .head_args
                                    .iter()
                                    .map(|a| subst.apply_term(a))
                                    .collect();
                                if !target_args.is_ground() {
                                    continue;
                                }
                                let key = (rule.head_pos, rule.head_pred, target_args);
                                if signed_units.contains_key(&key) {
                                    continue;
                                }
                                let mark = arena.len();
                                if let Some(derived_cid) = resolve_clause_with_signed_units(
                                    rule.cid,
                                    lit_units,
                                    rule.head_pos,
                                    max_arena,
                                    sym_sorts,
                                    arena,
                                ) {
                                    if commit_pred_unit(
                                        derived_cid,
                                        mark,
                                        deep,
                                        arena,
                                        &mut signed_units,
                                        &mut units_by_signed_pred,
                                        &mut carriers,
                                        &mut seen_derived_units,
                                        &mut subterm_set,
                                        &mut seeded,
                                    ) {
                                        added_this_round += 1;
                                    }
                                }
                            }
                        }
                    }
                }
                if added_this_round == 0
                    || seeded.len() >= max_guard_units
                    || arena.len() >= max_arena
                {
                    break;
                }
            }
        }

        // Phase 2a: Strip signed guards off compound-head equations matching `compound_subterms`,
        // exposing newly derived RHS subterms for outer round 2.
        if !eq_rules.is_empty() && eq_seeded < max_guard_eqs && arena.len() < max_arena {
            for rule in &eq_rules {
                if eq_seeded >= max_guard_eqs || arena.len() >= max_arena {
                    break;
                }
                if !meter.tick() {
                    return Err(());
                }
                if guard_match_order(&rule.guards, &units_by_signed_pred).is_none() {
                    continue;
                }
                let patterns: [Option<&FoTerm>; 2] = [
                    rule.lhs_covers_all.then_some(&rule.lhs),
                    rule.rhs_covers_all.then_some(&rule.rhs),
                ];
                for pat in patterns.into_iter().flatten() {
                    let Some(ph) = pat.head_sym() else {
                        continue;
                    };
                    let Some(cands) = subterms_by_head.get(&ph) else {
                        continue;
                    };
                    for t in cands {
                        if eq_seeded >= max_guard_eqs || arena.len() >= max_arena {
                            break;
                        }
                        if !meter.tick() {
                            return Err(());
                        }
                        let mut subst = FoSubst::new();
                        if !match_into(pat, t, sym_sorts, &mut subst) {
                            continue;
                        }
                        let gl = subst.apply_term(&rule.lhs);
                        let gr = subst.apply_term(&rule.rhs);
                        if gl == gr || !gl.is_ground() || !gr.is_ground() {
                            continue;
                        }
                        let mut lit_units: Vec<(usize, ClauseId)> =
                            Vec::with_capacity(rule.guards.len());
                        let mut all_ok = true;
                        for g in &rule.guards {
                            let g_nargs: FoArgs =
                                g.args.iter().map(|a| subst.apply_term(a)).collect();
                            if let Some(&uc) = signed_units.get(&(g.req_pos, g.pred, g_nargs)) {
                                lit_units.push((g.lit_idx, uc));
                            } else {
                                all_ok = false;
                                break;
                            }
                        }
                        if !all_ok {
                            continue;
                        }
                        let mark = arena.len();
                        if let Some(derived_cid) = resolve_clause_with_signed_units(
                            rule.cid, &lit_units, true, max_arena, sym_sorts, arena,
                        ) {
                            if commit_eq_unit(
                                derived_cid,
                                mark,
                                outer_round == 0,
                                arena,
                                &mut seen_eqs,
                                &mut subterm_set,
                                &mut seeded,
                            ) {
                                eq_seeded += 1;
                            }
                        }
                    }
                }
            }
        }

        // Phase 2b: Forward guard-driven equality rules (e.g. `redefinition_r2_funct_2`:
        // typing guards ∧ `r2_funct_2(A, B, C, D) => C = D`).
        if !fwd_eq_rules.is_empty()
            && eq_seeded < max_guard_eqs
            && fwd_eq_seeded < MAX_SEED_FWD_EQS
            && arena.len() < max_arena
        {
            let mut chosen_buf: Vec<(usize, ClauseId)> = Vec::with_capacity(10);
            let mut fwd_matches: Vec<(FoSubst, Vec<(usize, ClauseId)>)> = Vec::new();
            for rule in &fwd_eq_rules {
                if eq_seeded >= max_guard_eqs
                    || fwd_eq_seeded >= MAX_SEED_FWD_EQS
                    || arena.len() >= max_arena
                {
                    break;
                }
                if !meter.tick() {
                    return Err(());
                }
                let Some(order) = guard_match_order(&rule.guards, &units_by_signed_pred) else {
                    continue;
                };
                fwd_matches.clear();
                chosen_buf.clear();
                let mut steps = 0usize;
                match_signed_guards_bt(
                    &rule.guards,
                    &order,
                    0,
                    &FoSubst::new(),
                    &mut chosen_buf,
                    &units_by_signed_pred,
                    sym_sorts,
                    &mut steps,
                    MAX_FWD_GUARD_STEPS_PER_RULE,
                    16,
                    &mut meter,
                    &mut fwd_matches,
                );
                if meter.exhausted {
                    return Err(());
                }
                for (subst, lit_units) in &fwd_matches {
                    if eq_seeded >= max_guard_eqs
                        || fwd_eq_seeded >= MAX_SEED_FWD_EQS
                        || arena.len() >= max_arena
                    {
                        break;
                    }
                    let gl = subst.apply_term(&rule.lhs);
                    let gr = subst.apply_term(&rule.rhs);
                    if gl == gr || !gl.is_ground() || !gr.is_ground() {
                        continue;
                    }
                    let mark = arena.len();
                    if let Some(derived_cid) = resolve_clause_with_signed_units(
                        rule.cid, lit_units, true, max_arena, sym_sorts, arena,
                    ) {
                        if commit_eq_unit(
                            derived_cid,
                            mark,
                            outer_round == 0,
                            arena,
                            &mut seen_eqs,
                            &mut subterm_set,
                            &mut seeded,
                        ) {
                            eq_seeded += 1;
                            fwd_eq_seeded += 1;
                        }
                    }
                }
            }
        }

        if subterm_set.len() == subterms_before_round
            || (deep && seeded.len() >= max_guard_units / 2)
        {
            break;
        }
    }

    // Phase 3 (extended Tier-2/3 seeding): Partial Unary-Guard Parameter Specialization.
    // When a conjecture ground constant `a` carries `>= 2` signed unary guards (e.g. a Mizar40 /
    // Isabelle / HOL4 structure parameter `~v2_struct_0(a), v3_group_1(a), l6_algstr_0(a), ...`),
    // discharge ALL matching unary guards `±P_1(V), ..., ±P_k(V)` (`k >= 2`) on a shared variable
    // `V := a` in multi-guard clauses (3..=16 lits -> 1..=8 lits) via exact 0-TCB resolution so
    // guarded algebraic/relational axioms immediately become compact 2..5-lit clauses eligible for
    // conditional demodulation, URR, and low-weight saturation!
    if deep && !conj_consts.is_empty() && arena.len() < max_arena {
        let mut unary_by_const: HashMap<FoTerm, HashMap<(bool, SymId), ClauseId>> = HashMap::new();
        for ((pos, pred, args), &ucid) in &signed_units {
            if args.len() == 1 && conj_consts.contains(&args[0]) {
                unary_by_const
                    .entry(args[0].clone())
                    .or_default()
                    .insert((*pos, *pred), ucid);
            }
        }
        let mut spec_params: Vec<(FoTerm, u16, HashMap<(bool, SymId), ClauseId>)> = unary_by_const
            .into_iter()
            .filter(|(_, m)| m.len() >= 2)
            .map(|(t, m)| {
                let sort = super::super::term::term_sort(&t, sym_sorts);
                (t, sort, m)
            })
            .collect();
        spec_params.sort_by(|a, b| b.2.len().cmp(&a.2.len()).then_with(|| a.0.cmp(&b.0)));
        spec_params.truncate(MAX_SPEC_PARAMS);

        if !spec_params.is_empty() {
            let mut cands: Vec<(bool, usize, std::cmp::Reverse<usize>, ClauseId, Vec<(usize, ClauseId)>)> =
                Vec::new();
            let mut per_var: Vec<(VarId, Vec<(usize, bool, SymId)>)> = Vec::new();
            for &cid in input_cids {
                if !meter.tick() {
                    return Err(());
                }
                let cl = arena.get(cid);
                if cl.deriv_dist == 0 || !(3..=16).contains(&cl.lits.len()) {
                    continue;
                }
                per_var.clear();
                let mut has_eq = false;
                for (li, lit) in cl.lits.iter().enumerate() {
                    match &lit.atom {
                        FoAtom::Pred(p, args) if args.len() == 1 => {
                            if let FoTerm::Var(v) = args[0] {
                                if let Some((_, list)) = per_var.iter_mut().find(|(vv, _)| *vv == v)
                                {
                                    list.push((li, !lit.positive, *p));
                                } else {
                                    per_var.push((v, vec![(li, !lit.positive, *p)]));
                                }
                            }
                        }
                        FoAtom::Eq(_, _) if lit.positive => has_eq = true,
                        _ => {}
                    }
                }
                let Some((best_v, guards)) = per_var
                    .iter()
                    .filter(|(_, g)| g.len() >= 2)
                    .max_by_key(|(_, g)| g.len())
                else {
                    continue;
                };
                let k = guards.len();
                let rem = cl.lits.len().saturating_sub(k);
                if !(1..=8).contains(&rem) {
                    continue;
                }
                // Ensure `best_v` actually appears in at least one remaining literal so the
                // specialization binds a genuine parameter rather than a disconnected guard var.
                let mut v_in_rem = false;
                for (li, lit) in cl.lits.iter().enumerate() {
                    if guards.iter().any(|(gi, _, _)| *gi == li) {
                        continue;
                    }
                    let mut lvars = BTreeSet::new();
                    lit.collect_vars(&mut lvars);
                    if lvars.contains(best_v) {
                        v_in_rem = true;
                        break;
                    }
                }
                if !v_in_rem {
                    continue;
                }
                for (_, psort, umap) in &spec_params {
                    if *psort != best_v.sort() || umap.len() < k {
                        continue;
                    }
                    let mut lit_units = Vec::with_capacity(k);
                    let mut all_ok = true;
                    for &(li, req_pos, pred) in guards {
                        if let Some(&ucid) = umap.get(&(req_pos, pred)) {
                            lit_units.push((li, ucid));
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok {
                        cands.push((!has_eq, rem, std::cmp::Reverse(k), cid, lit_units));
                    }
                }
            }
            cands.sort_by_key(|&(no_eq, rem, rev_k, cid, _)| (no_eq, rem, rev_k, cid));
            let mut seen_partial: HashSet<Vec<FoLit>> = HashSet::new();
            let mut emitted_partial = 0usize;
            for (_, _, _, cid, lit_units) in cands {
                if emitted_partial >= MAX_PARTIAL_SPEC || arena.len() >= max_arena {
                    break;
                }
                if !meter.tick() {
                    return Err(());
                }
                let mark = arena.len();
                let Some(new_cid) = resolve_clause_with_signed_units_partial(
                    cid, &lit_units, max_arena, sym_sorts, arena,
                ) else {
                    continue;
                };
                let cl = arena.get(new_cid);
                if cl.is_tautology() || !seen_partial.insert(cl.lits.clone()) {
                    arena.truncate(mark);
                    continue;
                }
                seeded.push(new_cid);
                emitted_partial += 1;
            }
        }
    }

    Ok(seeded)
}

/// Tier-2 1-guard existential-constructor startup seeding: resolves 2-literal clauses
/// `¬P(p̄) ∨ X = ctor(s̄)` (where `p̄` has a compound term, `X` occurs in `p̄`, and `ctor` has
/// a registered projector or injectivity rule) against matching input ground positive units
/// `+P(ḡ)` BEFORE ground demodulation can erase the compound trigger `P(ḡ)`!
pub(in crate::engines::superposition) fn seed_one_guard_ctor_eqs(
    input_cids: &[ClauseId],
    projectors_by_ctor: &HashMap<SymId, Vec<(ClauseId, bool)>>,
    injectivity_rules: &HashMap<SymId, Vec<InjectivityRule>>,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
) -> Vec<ClauseId> {
    let mut pos_ground: HashMap<SymId, Vec<(FoArgs, ClauseId)>> = HashMap::new();
    let mut rules: Vec<(ClauseId, SymId, FoArgs, SymId, bool)> = Vec::new();
    for &cid in input_cids {
        let cl = arena.get(cid);
        if cl.lits.len() == 1 && cl.lits[0].positive {
            if let FoAtom::Pred(p, args) = &cl.lits[0].atom {
                if args.iter().all(FoTerm::is_ground) {
                    pos_ground.entry(*p).or_default().push((args.clone(), cid));
                }
            }
        } else if cl.lits.len() == 2 && cl.lits[0].positive != cl.lits[1].positive {
            let (neg_l, pos_l) = if cl.lits[0].positive {
                (&cl.lits[1], &cl.lits[0])
            } else {
                (&cl.lits[0], &cl.lits[1])
            };
            let FoAtom::Pred(p, pargs) = &neg_l.atom else {
                continue;
            };
            if !pargs
                .iter()
                .any(|a| matches!(a, FoTerm::App(_, sub) if !sub.is_empty()))
            {
                continue;
            }
            let FoAtom::Eq(el, er) = &pos_l.atom else {
                continue;
            };
            let mut neg_vars = BTreeSet::new();
            neg_l.collect_vars(&mut neg_vars);
            for (var_side, ctor_side, ctor_is_lhs) in [(el, er, false), (er, el, true)] {
                if let (FoTerm::Var(v), FoTerm::App(ctor_sym, cargs)) = (var_side, ctor_side) {
                    if !cargs.is_empty()
                        && neg_vars.contains(v)
                        && (projectors_by_ctor.contains_key(ctor_sym)
                            || injectivity_rules.contains_key(ctor_sym))
                    {
                        rules.push((cid, *p, pargs.clone(), *ctor_sym, ctor_is_lhs));
                        break;
                    }
                }
            }
        }
    }
    let mut out: Vec<ClauseId> = Vec::new();
    let mut eq_count = 0usize;
    'outer: for (rcid, pred, pargs, ctor_sym, ctor_is_lhs) in rules {
        let Some(units) = pos_ground.get(&pred) else {
            continue;
        };
        for (uargs, ucid) in units {
            if uargs.len() != pargs.len() {
                continue;
            }
            let mut subst = FoSubst::new();
            let mut ok = true;
            for (pa, ua) in pargs.iter().zip(uargs.iter()) {
                if !match_into(pa, ua, sym_sorts, &mut subst) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            if let Some(eq_cid) = resolve_horn_with_ground_units(rcid, &[*ucid], sym_sorts, arena) {
                out.push(eq_cid);
                eq_count += 1;
                if let Some(projs) = projectors_by_ctor.get(&ctor_sym) {
                    for &(proj_cid, proj_lhs_is_left) in projs {
                        if let Some(p_cid) = derive_constructor_projector_lemma(
                            eq_cid,
                            ctor_is_lhs,
                            proj_cid,
                            proj_lhs_is_left,
                            sym_sorts,
                            arena,
                        ) {
                            out.push(p_cid);
                        }
                    }
                }
                if eq_count >= 16 {
                    break 'outer;
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::cnf::{CnfStep, InputClauseMeta, InputSource};
    use std::sync::Arc;

    fn mk_input(arena: &mut ClauseArena, lits: Vec<FoLit>, idx: usize) -> ClauseId {
        arena.alloc(
            lits,
            StepOrigin::Input(InputClauseMeta {
                source: InputSource::Premise(idx),
                root_source: InputSource::Premise(idx),
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: false,
            }),
            0,
            0,
        )
    }

    #[test]
    fn alias_safety_rejects_recursive_and_nonlinear_and_deduplicates_nonground_heads() {
        let f = SymId(1);
        let g = SymId(2);
        let p = SymId(3);
        let q = SymId(4);
        let a = FoTerm::constant(SymId(5));
        let x = FoTerm::Var(VarId::new(0, 0));
        let y = FoTerm::Var(VarId::new(1, 0));

        // Recursive `f(X) -> g(f(X))` and non-linear `f(X) -> g(X, X)` must be rejected.
        assert!(!is_safe_linear_alias(
            f,
            &FoTerm::app(f, vec![x.clone()]),
            &FoTerm::app(g, vec![FoTerm::app(f, vec![x.clone()])]),
        ));
        assert!(!is_safe_linear_alias(
            f,
            &FoTerm::app(f, vec![x.clone()]),
            &FoTerm::app(g, vec![x.clone(), x.clone()]),
        ));
        // Safe linear alias `f(X) -> g(X)` is accepted.
        assert!(is_safe_linear_alias(
            f,
            &FoTerm::app(f, vec![x.clone()]),
            &FoTerm::app(g, vec![x.clone()]),
        ));

        // Non-ground head deduplication + `max_arena` enforcement:
        // `P(a)`, `¬P(X) ∨ Q(f(X, Y))`, and 3 distinct subterms `f(a, c1..c3)` must emit
        // `Q(f(a, Y))` AT MOST ONCE without polluting `signed_units` or leaking dead clauses!
        let mut arena = ClauseArena::new();
        let c_pa = mk_input(
            &mut arena,
            vec![FoLit {
                positive: true,
                atom: FoAtom::pred(p, vec![a.clone()]),
            }],
            0,
        );
        let c_rule = mk_input(
            &mut arena,
            vec![
                FoLit {
                    positive: false,
                    atom: FoAtom::pred(p, vec![x.clone()]),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(q, vec![FoTerm::app(f, vec![x, y])]),
                },
            ],
            1,
        );
        let mut inputs = vec![c_pa, c_rule];
        for k in 10..15u32 {
            inputs.push(mk_input(
                &mut arena,
                vec![FoLit {
                    positive: true,
                    atom: FoAtom::pred(
                        SymId(20),
                        vec![FoTerm::app(f, vec![a.clone(), FoTerm::constant(SymId(k))])],
                    ),
                }],
                k as usize,
            ));
        }
        let max_arena = arena.len() + 64;
        let seeded = seed_horn_guard_and_eq_units(
            &inputs,
            &[],
            true,
            max_arena,
            &[],
            &mut arena,
            |_| true,
        )
        .expect("seeding succeeds");
        assert_eq!(
            seeded.len(),
            1,
            "non-ground unit Q(f(a, Y)) must be emitted exactly once, got {}",
            seeded.len()
        );
        assert!(arena.len() <= max_arena);
    }
}
