//! Positive unit-resulting resolution and condensed detachment.
//! Adapted from `mrs-search::condensed_detachment` and Vampire URResolution.

use super::super::calculus::{binary_resolve_inferences, ClauseArena, StepOrigin};
use super::super::cnf::RawInputClause;
use super::super::term::{ClauseId, FoAtom, FoLit, FoTerm, SymId, SymMeta, VarId};
use super::super::unify::match_atom_orient;
use super::{compute_sine_levels, pop_from_age, pop_from_heap, SaturationOutcome};
use crate::engines::BudgetTracker;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet, VecDeque};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::engines::superposition) enum UrrMode {
    None,
    /// Condensed detachment (`is_a_theorem` / unary-predicate modus ponens rules): run fast
    /// dedicated CD pass with up to 40% budget.
    CondensedDetachment,
    /// General non-equality Horn-heavy theory (`>= 85%` Horn, pos units + neg goals + Horn rules):
    /// run bounded Positive URR pass with 20% budget.
    GeneralHornUrr,
}

/// Classify whether the problem is a Condensed Detachment or pure Horn-URR problem.
pub(in crate::engines::superposition) fn detect_urr_mode(
    inputs: &[RawInputClause],
    surviving: &[usize],
) -> UrrMode {
    if surviving.is_empty() {
        return UrrMode::None;
    }
    let mut horn_cnt = 0usize;
    let mut eq_clause_cnt = 0usize;
    let mut pos_unit_preds: HashSet<SymId> = HashSet::new();
    let mut neg_goal_preds: HashSet<SymId> = HashSet::new();
    let mut horn_rule_cnt = 0usize;
    let mut cd_preds: HashSet<SymId> = HashSet::new();

    for &idx in surviving {
        let cl = &inputs[idx];
        let mut pos_cnt = 0usize;
        let mut neg_cnt = 0usize;
        let mut has_eq = false;
        let mut pos_lit: Option<&FoLit> = None;
        for l in &cl.lits {
            if matches!(l.atom, FoAtom::Eq(_, _)) {
                has_eq = true;
            }
            if l.positive {
                pos_cnt += 1;
                pos_lit = Some(l);
            } else {
                neg_cnt += 1;
            }
        }
        if has_eq {
            eq_clause_cnt += 1;
        }
        if pos_cnt <= 1 {
            horn_cnt += 1;
        }
        if !has_eq && pos_cnt == 1 && neg_cnt == 0 {
            if let Some(FoLit {
                atom: FoAtom::Pred(p, _),
                ..
            }) = pos_lit
            {
                pos_unit_preds.insert(*p);
            }
        } else if !has_eq && pos_cnt == 0 && (1..=4).contains(&neg_cnt) {
            for l in &cl.lits {
                if let FoAtom::Pred(p, _) = &l.atom {
                    neg_goal_preds.insert(*p);
                }
            }
        } else if !has_eq && pos_cnt == 1 && (1..=4).contains(&neg_cnt) {
            horn_rule_cnt += 1;
            // Detect unary condensed detachment rule `卢P(X) 鈭?卢P(op(X, Y)) 鈭?+P(Y)` (any order).
            if neg_cnt == 2 {
                if let Some(FoLit {
                    atom: FoAtom::Pred(hp, hargs),
                    ..
                }) = pos_lit
                {
                    if hargs.len() == 1 {
                        let mut neg_unary: Vec<&FoTerm> = Vec::with_capacity(2);
                        for l in &cl.lits {
                            if !l.positive {
                                if let FoAtom::Pred(np, nargs) = &l.atom {
                                    if np == hp && nargs.len() == 1 {
                                        neg_unary.push(&nargs[0]);
                                    }
                                }
                            }
                        }
                        if neg_unary.len() == 2 {
                            let one_var = matches!(neg_unary[0], FoTerm::Var(_))
                                || matches!(neg_unary[1], FoTerm::Var(_));
                            let one_app = matches!(neg_unary[0], FoTerm::App(_, a) if !a.is_empty())
                                || matches!(neg_unary[1], FoTerm::App(_, a) if !a.is_empty());
                            if one_var && one_app {
                                cd_preds.insert(*hp);
                            }
                        }
                    }
                }
            }
        }
    }

    let n = surviving.len();
    if horn_rule_cnt == 0 || pos_unit_preds.is_empty() || neg_goal_preds.is_empty() {
        return UrrMode::None;
    }
    if horn_cnt * 100 >= n * 80
        && eq_clause_cnt * 100 <= n * 10
        && cd_preds
            .iter()
            .any(|p| pos_unit_preds.contains(p) && neg_goal_preds.contains(p))
    {
        return UrrMode::CondensedDetachment;
    }
    if n >= 12 && eq_clause_cnt == 0 && horn_cnt * 100 >= n * 85 {
        return UrrMode::GeneralHornUrr;
    }
    UrrMode::None
}

fn canonicalize_term_vars(term: &FoTerm, map: &mut Vec<(VarId, VarId)>) -> FoTerm {
    match term {
        FoTerm::Var(v) => {
            if let Some((_, nv)) = map.iter().find(|(k, _)| *k == *v) {
                FoTerm::Var(*nv)
            } else {
                let nv = VarId::new(map.len() as u32, v.sort());
                map.push((*v, nv));
                FoTerm::Var(nv)
            }
        }
        FoTerm::App(f, args) => FoTerm::App(
            *f,
            args.iter()
                .map(|a| canonicalize_term_vars(a, map))
                .collect(),
        ),
    }
}

fn canonicalize_atom_vars(atom: &FoAtom) -> FoAtom {
    let mut map = Vec::with_capacity(8);
    match atom {
        FoAtom::Pred(p, args) => FoAtom::Pred(
            *p,
            args.iter()
                .map(|a| canonicalize_term_vars(a, &mut map))
                .collect(),
        ),
        FoAtom::Eq(l, r) => FoAtom::Eq(
            canonicalize_term_vars(l, &mut map),
            canonicalize_term_vars(r, &mut map),
        ),
    }
}

struct UrrUnit {
    cid: ClauseId,
    atom: FoAtom,
    weight: usize,
    arg0_head: Option<SymId>,
    alive: bool,
}

struct UrrRule {
    cid: ClauseId,
    max_var: u32,
    neg_lits: Vec<(usize, SymId, Option<SymId>)>,
}

/// Goal-directed Positive URR / Condensed Detachment given-unit saturation pass.
/// Every inference is recorded as ordinary `StepOrigin::Resolution` in `ClauseArena`,
/// guaranteeing 100% compatibility with `reconstruct_refutation` and `felix-kernel` replay.
pub(in crate::engines::superposition) fn run_positive_urr_pass(
    inputs: &[RawInputClause],
    base_surviving: &[usize],
    mode: UrrMode,
    table: &SymMeta,
    budget: &mut BudgetTracker,
    pass_work_cap: usize,
) -> SaturationOutcome {
    // On large Horn theories (`>= 64` clauses), apply generous SInE (`tol=3.0, depth=10`).
    let active_indices: Vec<usize> = if base_surviving.len() >= 64 {
        let levels = compute_sine_levels(inputs, base_surviving, table, 10, 30, 0, false);
        let kept: Vec<usize> = base_surviving
            .iter()
            .enumerate()
            .filter_map(|(pos, &idx)| {
                (inputs[idx].meta.is_conjecture || levels[pos] <= 10).then_some(idx)
            })
            .collect();
        if kept.iter().any(|&i| !inputs[i].meta.is_conjecture) {
            kept
        } else {
            base_surviving.to_vec()
        }
    } else {
        base_surviving.to_vec()
    };

    let mut work_used = 0usize;
    let mut clauses_generated = 0usize;

    let mut arena = ClauseArena::new();
    let mut neg_goals: Vec<ClauseId> = Vec::new();
    let mut horn_rules: Vec<UrrRule> = Vec::new();
    let mut init_units: Vec<ClauseId> = Vec::new();

    for idx in active_indices {
        let inp = &inputs[idx];
        let has_eq = inp.lits.iter().any(|l| matches!(l.atom, FoAtom::Eq(_, _)));
        if has_eq {
            continue;
        }
        let pos_cnt = inp.lits.iter().filter(|l| l.positive).count();
        let neg_cnt = inp.lits.len() - pos_cnt;
        let cid = arena.alloc(
            inp.lits.clone(),
            StepOrigin::Input(inp.meta.clone()),
            0,
            if inp.meta.is_conjecture { 0 } else { 1 },
        );
        clauses_generated += 1;
        if pos_cnt == 1 && neg_cnt == 0 {
            init_units.push(cid);
        } else if pos_cnt == 0 && (1..=4).contains(&neg_cnt) {
            neg_goals.push(cid);
        } else if pos_cnt == 1 && (1..=4).contains(&neg_cnt) {
            let mut neg_lits = Vec::with_capacity(neg_cnt);
            for (li, l) in inp.lits.iter().enumerate() {
                if !l.positive {
                    if let FoAtom::Pred(p, args) = &l.atom {
                        let a0 = args.first().and_then(FoTerm::head_sym);
                        neg_lits.push((li, *p, a0));
                    }
                }
            }
            if neg_lits.len() == neg_cnt {
                let max_var = arena.get(cid).max_var();
                horn_rules.push(UrrRule {
                    cid,
                    max_var,
                    neg_lits,
                });
            }
        }
    }

    if init_units.is_empty() || neg_goals.is_empty() || horn_rules.is_empty() {
        return SaturationOutcome::Saturated {
            work_used,
            clauses_generated,
            complete: false,
        };
    }

    // Collect non-var subterm signatures from `neg_goals` for goal-overlap guidance!
    let mut goal_subterms: HashSet<FoTerm> = HashSet::new();
    let mut goal_shapes: HashSet<(SymId, Option<SymId>, Option<SymId>)> = HashSet::new();
    let mut goal_max_w = 0usize;
    {
        let mut stack: Vec<&FoTerm> = Vec::new();
        for &gcid in &neg_goals {
            for l in &arena.get(gcid).lits {
                if let FoAtom::Pred(_, args) = &l.atom {
                    for a in args {
                        goal_max_w = goal_max_w.max(a.weight());
                        stack.push(a);
                    }
                }
            }
        }
        while let Some(t) = stack.pop() {
            if let FoTerm::App(f, args) = t {
                if !args.is_empty() {
                    goal_subterms.insert(t.clone());
                    let a0 = args.first().and_then(FoTerm::head_sym);
                    let a1 = args.get(1).and_then(FoTerm::head_sym);
                    goal_shapes.insert((*f, a0, a1));
                }
                for a in args {
                    stack.push(a);
                }
            }
        }
    }

    let max_unit_weight: usize = match mode {
        UrrMode::CondensedDetachment => goal_max_w.saturating_add(16).clamp(32, 56),
        UrrMode::GeneralHornUrr | UrrMode::None => goal_max_w.saturating_add(20).clamp(40, 64),
    };
    let max_units: usize = if budget.is_tier2() {
        budget.max_clauses().min(8192)
    } else {
        budget.max_clauses().min(4096)
    };
    let max_arena: usize = max_units.saturating_mul(5);

    let score_unit = |atom: &FoAtom, weight: usize, depth: u16| -> usize {
        let mut overlap = 0usize;
        if let FoAtom::Pred(_, args) = atom {
            let mut stack: Vec<&FoTerm> = args.iter().collect();
            while let Some(t) = stack.pop() {
                if let FoTerm::App(f, sub) = t {
                    if !sub.is_empty() {
                        if goal_subterms.contains(t) {
                            overlap += 3;
                        } else {
                            let a0 = sub.first().and_then(FoTerm::head_sym);
                            let a1 = sub.get(1).and_then(FoTerm::head_sym);
                            if goal_shapes.contains(&(*f, a0, a1)) {
                                overlap += 1;
                            }
                        }
                    }
                    for a in sub {
                        stack.push(a);
                    }
                }
            }
        }
        let base = weight
            .saturating_mul(4)
            .saturating_add((depth as usize).saturating_mul(2));
        base.saturating_sub(overlap.saturating_mul(3)).max(1)
    };

    let mut active_by_pred: HashMap<SymId, Vec<UrrUnit>> = HashMap::new();
    let mut seen_units: HashSet<FoAtom> = HashSet::new();
    let mut passive_score: BinaryHeap<Reverse<(usize, usize, u32)>> = BinaryHeap::new();
    let mut passive_age: VecDeque<ClauseId> = VecDeque::new();
    let mut unit_depths: HashMap<ClauseId, u16> = HashMap::new();
    let mut popped: Vec<bool> = Vec::new();
    let mut retained_units = 0usize;

    let check_fresh_unit_against_goals = |u_cid: ClauseId,
                                          u_pred: SymId,
                                          u_a0: Option<SymId>,
                                          neg_goals: &[ClauseId],
                                          active_by_pred: &HashMap<SymId, Vec<UrrUnit>>,
                                          arena: &mut ClauseArena|
     -> Option<ClauseId> {
        let mut tmp = Vec::new();
        for &gcid in neg_goals {
            let matches: Vec<usize> = {
                let gcl = arena.get(gcid);
                gcl.lits
                    .iter()
                    .enumerate()
                    .filter_map(|(i, l)| match &l.atom {
                        FoAtom::Pred(p, args) if *p == u_pred => {
                            let ga0 = args.first().and_then(FoTerm::head_sym);
                            match (ga0, u_a0) {
                                (Some(a), Some(b)) if a != b => None,
                                _ => Some(i),
                            }
                        }
                        _ => None,
                    })
                    .collect()
            };
            if matches.is_empty() {
                continue;
            }
            let g_max_var = arena.get(gcid).max_var();
            for gi in matches {
                tmp.clear();
                binary_resolve_inferences(
                    gcid,
                    &[gi],
                    g_max_var,
                    u_cid,
                    &[0],
                    table.ret_sorts(),
                    arena,
                    0,
                    &mut tmp,
                );
                for &rcid in &tmp {
                    if arena.get(rcid).is_empty() {
                        return Some(rcid);
                    }
                    let mut steps_left = 32usize;
                    if let Some(empty) = try_refute_neg_goal(
                        rcid,
                        active_by_pred,
                        table.ret_sorts(),
                        arena,
                        &mut steps_left,
                    ) {
                        return Some(empty);
                    }
                }
            }
        }
        None
    };

    let is_unit_subsumed = |pred: SymId,
                            atom: &FoAtom,
                            weight: usize,
                            a0: Option<SymId>,
                            active_by_pred: &HashMap<SymId, Vec<UrrUnit>>|
     -> bool {
        let Some(bucket) = active_by_pred.get(&pred) else {
            return false;
        };
        let mut checked = 0usize;
        for u in bucket.iter().rev() {
            if !u.alive || u.weight > weight {
                continue;
            }
            if let (Some(u0), Some(t0)) = (u.arg0_head, a0) {
                if u0 != t0 {
                    continue;
                }
            }
            checked += 1;
            if checked > 256 {
                break;
            }
            if match_atom_orient(&u.atom, atom, table.ret_sorts()).is_some() {
                return true;
            }
        }
        false
    };

    // Seed initial positive units and immediately check against goals!
    for u_cid in init_units {
        let (pred, atom, weight, a0) = {
            let cl = arena.get(u_cid);
            let FoAtom::Pred(p, args) = &cl.lits[0].atom else {
                continue;
            };
            (
                *p,
                cl.lits[0].atom.clone(),
                cl.lits[0].weight(),
                args.first().and_then(FoTerm::head_sym),
            )
        };
        if let Some(empty) =
            check_fresh_unit_against_goals(u_cid, pred, a0, &neg_goals, &active_by_pred, &mut arena)
        {
            return SaturationOutcome::Refuted {
                arena,
                empty_clause: empty,
                work_used,
                clauses_generated,
            };
        }
        let canon = canonicalize_atom_vars(&atom);
        if seen_units.insert(canon) {
            let sc = score_unit(&atom, weight, 0);
            unit_depths.insert(u_cid, 0);
            passive_score.push(Reverse((sc, weight, u_cid.0)));
            passive_age.push_back(u_cid);
            retained_units += 1;
        }
    }

    let mut step = 0usize;
    let mut tmp_res = Vec::new();
    let mut derived_units = Vec::new();

    loop {
        if retained_units >= max_units || arena.len() >= max_arena {
            return SaturationOutcome::ClauseLimit {
                work_used,
                clauses_generated,
                split_candidates: Vec::new(),
                demod_goals: Vec::new(),
            };
        }
        let next_opt = if step % 6 == 5 {
            pop_from_age(&mut passive_age, &mut popped)
                .or_else(|| pop_from_heap(&mut passive_score, &mut popped))
        } else {
            pop_from_heap(&mut passive_score, &mut popped)
                .or_else(|| pop_from_age(&mut passive_age, &mut popped))
        };
        let Some(g_cid) = next_opt else {
            return SaturationOutcome::Saturated {
                work_used,
                clauses_generated,
                complete: false,
            };
        };
        step += 1;
        if work_used.saturating_add(1) > pass_work_cap || !budget.consume_work(1) {
            return SaturationOutcome::BudgetExhausted {
                work_used,
                clauses_generated,
                split_candidates: Vec::new(),
                demod_goals: Vec::new(),
            };
        }
        work_used += 1;

        let (g_pred, g_atom, g_weight, g_a0) = {
            let cl = arena.get(g_cid);
            let FoAtom::Pred(p, args) = &cl.lits[0].atom else {
                continue;
            };
            (
                *p,
                cl.lits[0].atom.clone(),
                cl.lits[0].weight(),
                args.first().and_then(FoTerm::head_sym),
            )
        };
        let g_depth = unit_depths.get(&g_cid).copied().unwrap_or(0);

        // Forward subsumption check before activating `g_cid`.
        if is_unit_subsumed(g_pred, &g_atom, g_weight, g_a0, &active_by_pred) {
            continue;
        }
        // Backward subsumption: deactivate strictly weaker/heavier active units subsumed by `g_cid`.
        if let Some(bucket) = active_by_pred.get_mut(&g_pred) {
            for u in bucket.iter_mut() {
                if u.alive && u.weight >= g_weight {
                    let a0_ok = match (g_a0, u.arg0_head) {
                        (Some(a), Some(b)) => a == b,
                        (Some(_), None) => false,
                        _ => true,
                    };
                    if a0_ok && match_atom_orient(&g_atom, &u.atom, table.ret_sorts()).is_some() {
                        u.alive = false;
                    }
                }
            }
        }
        active_by_pred.entry(g_pred).or_default().push(UrrUnit {
            cid: g_cid,
            atom: g_atom,
            weight: g_weight,
            arg0_head: g_a0,
            alive: true,
        });

        // Re-check multi-literal negative goals now that `g_cid` is active!
        if let Some(empty) = check_fresh_unit_against_goals(
            g_cid,
            g_pred,
            g_a0,
            &neg_goals,
            &active_by_pred,
            &mut arena,
        ) {
            return SaturationOutcome::Refuted {
                arena,
                empty_clause: empty,
                work_used,
                clauses_generated,
            };
        }

        // Fire Positive URR / Condensed Detachment across all matching Horn rules!
        derived_units.clear();
        for rule in &horn_rules {
            for &(neg_idx, r_pred, r_a0) in &rule.neg_lits {
                if r_pred != g_pred {
                    continue;
                }
                if let (Some(req), Some(have)) = (r_a0, g_a0) {
                    if req != have {
                        continue;
                    }
                }
                tmp_res.clear();
                binary_resolve_inferences(
                    rule.cid,
                    &[neg_idx],
                    rule.max_var,
                    g_cid,
                    &[0],
                    table.ret_sorts(),
                    &mut arena,
                    0,
                    &mut tmp_res,
                );
                for &r1_cid in &tmp_res {
                    clauses_generated += 1;
                    let r1_len = arena.get(r1_cid).lits.len();
                    if r1_len == 1 {
                        if arena.get(r1_cid).lits[0].weight() <= max_unit_weight {
                            derived_units.push(r1_cid);
                        }
                    } else {
                        let mut attempts = 0usize;
                        let max_attempts = if mode == UrrMode::CondensedDetachment {
                            384
                        } else {
                            192
                        };
                        let ok = resolve_horn_tail(
                            r1_cid,
                            &active_by_pred,
                            table.ret_sorts(),
                            max_unit_weight,
                            &mut arena,
                            budget,
                            &mut work_used,
                            pass_work_cap,
                            &mut clauses_generated,
                            &mut attempts,
                            max_attempts,
                            &mut derived_units,
                        );
                        if !ok {
                            return SaturationOutcome::BudgetExhausted {
                                work_used,
                                clauses_generated,
                                split_candidates: Vec::new(),
                                demod_goals: Vec::new(),
                            };
                        }
                    }
                }
            }
        }

        let next_depth = g_depth.saturating_add(1);
        for u_cid in derived_units.drain(..) {
            let (u_pred, u_atom, u_weight, u_a0) = {
                let cl = arena.get(u_cid);
                if cl.lits.len() != 1 || !cl.lits[0].positive {
                    continue;
                }
                let FoAtom::Pred(p, args) = &cl.lits[0].atom else {
                    continue;
                };
                (
                    *p,
                    cl.lits[0].atom.clone(),
                    cl.lits[0].weight(),
                    args.first().and_then(FoTerm::head_sym),
                )
            };
            if let Some(empty) = check_fresh_unit_against_goals(
                u_cid,
                u_pred,
                u_a0,
                &neg_goals,
                &active_by_pred,
                &mut arena,
            ) {
                return SaturationOutcome::Refuted {
                    arena,
                    empty_clause: empty,
                    work_used,
                    clauses_generated,
                };
            }
            let canon = canonicalize_atom_vars(&u_atom);
            if !seen_units.insert(canon) {
                continue;
            }
            if is_unit_subsumed(u_pred, &u_atom, u_weight, u_a0, &active_by_pred) {
                continue;
            }
            let sc = score_unit(&u_atom, u_weight, next_depth);
            unit_depths.insert(u_cid, next_depth);
            passive_score.push(Reverse((sc, u_weight, u_cid.0)));
            passive_age.push_back(u_cid);
            retained_units += 1;
            if retained_units >= max_units {
                break;
            }
        }
    }
}

// Recursive helper: check if an all-negative goal clause `cur_cid` can be completely
// refuted against `active_by_pred` (plus an optional brand-new unit `fresh_cid`).
fn try_refute_neg_goal(
    cur_cid: ClauseId,
    active_by_pred: &HashMap<SymId, Vec<UrrUnit>>,
    sym_sorts: &[u16],
    arena: &mut ClauseArena,
    steps_left: &mut usize,
) -> Option<ClauseId> {
    if *steps_left == 0 {
        return None;
    }
    let (neg_idx, pred, a0, cur_max_var) = {
        let cl = arena.get(cur_cid);
        if cl.is_empty() {
            return Some(cur_cid);
        }
        // Pick most constrained negative literal (non-var arg0 first).
        let mut best = None;
        for (i, l) in cl.lits.iter().enumerate() {
            if let FoAtom::Pred(p, args) = &l.atom {
                let h0 = args.first().and_then(FoTerm::head_sym);
                let rank = (h0.is_none(), l.weight());
                if best.is_none_or(|(br, _, _, _)| rank < br) {
                    best = Some((rank, i, *p, h0));
                }
            }
        }
        let (_, i, p, h0) = best?;
        (i, p, h0, cl.max_var())
    };
    let bucket = active_by_pred.get(&pred)?;
    let mut tmp = Vec::new();
    for u in bucket {
        if !u.alive {
            continue;
        }
        if let (Some(req), Some(have)) = (a0, u.arg0_head) {
            if req != have {
                continue;
            }
        }
        if *steps_left == 0 {
            return None;
        }
        *steps_left -= 1;
        tmp.clear();
        binary_resolve_inferences(
            cur_cid,
            &[neg_idx],
            cur_max_var,
            u.cid,
            &[0],
            sym_sorts,
            arena,
            0,
            &mut tmp,
        );
        for &next_cid in &tmp {
            if arena.get(next_cid).is_empty() {
                return Some(next_cid);
            }
            if let Some(empty) =
                try_refute_neg_goal(next_cid, active_by_pred, sym_sorts, arena, steps_left)
            {
                return Some(empty);
            }
        }
    }
    None
}

// Recursive helper resolving remaining `1..=3` negative literals of a partially resolved
// Horn clause `cur_cid` against `active_by_pred`, collecting newly derived positive unit IDs.
#[allow(clippy::too_many_arguments)]
fn resolve_horn_tail(
    cur_cid: ClauseId,
    active_by_pred: &HashMap<SymId, Vec<UrrUnit>>,
    sym_sorts: &[u16],
    max_unit_weight: usize,
    arena: &mut ClauseArena,
    budget: &mut BudgetTracker,
    work_used: &mut usize,
    pass_work_cap: usize,
    clauses_generated: &mut usize,
    attempts: &mut usize,
    max_attempts: usize,
    out_units: &mut Vec<ClauseId>,
) -> bool {
    if *attempts >= max_attempts || out_units.len() >= 64 {
        return true;
    }
    let (neg_idx, pred, a0, cur_max_var, total_w) = {
        let cl = arena.get(cur_cid);
        if cl.lits.len() == 1 && cl.lits[0].positive {
            if cl.lits[0].weight() <= max_unit_weight {
                out_units.push(cur_cid);
            }
            return true;
        }
        // Pick the most constrained negative literal (non-var arg0, then heaviest).
        let mut best = None;
        for (i, l) in cl.lits.iter().enumerate() {
            if !l.positive {
                if let FoAtom::Pred(p, args) = &l.atom {
                    let h0 = args.first().and_then(FoTerm::head_sym);
                    let key = (h0.is_some(), l.weight());
                    if best.is_none_or(|(bk, _, _, _)| key > bk) {
                        best = Some((key, i, *p, h0));
                    }
                }
            }
        }
        let Some((_, i, p, h0)) = best else {
            return true;
        };
        (i, p, h0, cl.max_var(), cl.weight)
    };
    if total_w > max_unit_weight.saturating_mul(2) + 24 {
        return true;
    }
    let Some(bucket) = active_by_pred.get(&pred) else {
        return true;
    };
    let mut tmp = Vec::new();
    for u in bucket {
        if !u.alive {
            continue;
        }
        if *attempts >= max_attempts || out_units.len() >= 64 {
            break;
        }
        if let (Some(req), Some(have)) = (a0, u.arg0_head) {
            if req != have {
                continue;
            }
        }
        *attempts += 1;
        if (*attempts).is_multiple_of(4) {
            if (*work_used).saturating_add(1) > pass_work_cap || !budget.consume_work(1) {
                return false;
            }
            *work_used += 1;
        }
        tmp.clear();
        binary_resolve_inferences(
            cur_cid,
            &[neg_idx],
            cur_max_var,
            u.cid,
            &[0],
            sym_sorts,
            arena,
            0,
            &mut tmp,
        );
        for &next_cid in &tmp {
            *clauses_generated += 1;
            let ncl = arena.get(next_cid);
            if ncl.lits.len() == 1 && ncl.lits[0].positive {
                if ncl.lits[0].weight() <= max_unit_weight {
                    out_units.push(next_cid);
                }
            } else if ncl.weight <= max_unit_weight.saturating_mul(2) + 24
                && !resolve_horn_tail(
                    next_cid,
                    active_by_pred,
                    sym_sorts,
                    max_unit_weight,
                    arena,
                    budget,
                    work_used,
                    pass_work_cap,
                    clauses_generated,
                    attempts,
                    max_attempts,
                    out_units,
                )
            {
                return false;
            }
        }
    }
    true
}
