//! Select Skolem-free, variable-disjoint components for AVATAR case splits.

use super::super::calculus::{ClauseArena, UnitLitIndex};
use super::super::term::{ClauseId, FoAtom, FoLit, FoTerm, SymMeta, VarId};
use super::index::clause_signature;
use super::{ActiveEntry, SplitComponent};
use std::collections::HashSet;

fn term_is_skolem_free_ref_ctx(term: &FoTerm, table: &SymMeta) -> bool {
    match term {
        FoTerm::Var(_) => true,
        FoTerm::App(sym, args) => {
            table.is_skolem_free_term_sym(*sym)
                && args.iter().all(|a| term_is_skolem_free_ref_ctx(a, table))
        }
    }
}

fn atom_is_skolem_free_ref_ctx(atom: &FoAtom, table: &SymMeta) -> bool {
    match atom {
        FoAtom::Pred(sym, args) => {
            table.is_skolem_free_pred_sym(*sym)
                && args.iter().all(|a| term_is_skolem_free_ref_ctx(a, table))
        }
        FoAtom::Eq(l, r) => {
            l != r && term_is_skolem_free_ref_ctx(l, table) && term_is_skolem_free_ref_ctx(r, table)
        }
    }
}

fn visit_term_vars(term: &FoTerm, f: &mut impl FnMut(VarId)) {
    match term {
        FoTerm::Var(v) => f(*v),
        FoTerm::App(_, args) => {
            for a in args {
                visit_term_vars(a, f);
            }
        }
    }
}

fn visit_lit_vars(lit: &FoLit, f: &mut impl FnMut(VarId)) {
    match &lit.atom {
        FoAtom::Pred(_, args) => {
            for a in args {
                visit_term_vars(a, f);
            }
        }
        FoAtom::Eq(l, r) => {
            visit_term_vars(l, f);
            visit_term_vars(r, f);
        }
    }
}

/// Partition literals of a clause into variable-disjoint connected components (`C_1 ∨ ... ∨ C_k`).
/// Returns an empty `Vec` immediately with minimal allocation whenever the clause forms a single
/// connected component (`comp_cnt <= 1`).
pub(in crate::engines::superposition) fn partition_var_disjoint_components(
    lits: &[FoLit],
) -> Vec<(Vec<usize>, Vec<VarId>)> {
    let m = lits.len();
    if m < 2 {
        return Vec::new();
    }
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let mut stack_parent = [0usize; 16];
    let mut heap_parent: Vec<usize>;
    let parent: &mut [usize] = if m <= stack_parent.len() {
        for (i, slot) in stack_parent[..m].iter_mut().enumerate() {
            *slot = i;
        }
        &mut stack_parent[..m]
    } else {
        heap_parent = (0..m).collect();
        &mut heap_parent
    };

    let mut comp_cnt = m;
    // Stack-backed `(var, first_lit_idx)` map eliminates heap allocation on `<= 16`-var clauses.
    let mut stack_vars = [(VarId(0), 0usize); 16];
    let mut stack_vars_len = 0usize;
    let mut heap_vars: Vec<(VarId, usize)> = Vec::new();
    for (i, lit) in lits.iter().enumerate() {
        visit_lit_vars(lit, &mut |v| {
            let found = stack_vars[..stack_vars_len]
                .iter()
                .chain(heap_vars.iter())
                .find(|&&(k, _)| k == v)
                .map(|&(_, first)| first);
            if let Some(first) = found {
                let ri = find(parent, i);
                let rf = find(parent, first);
                if ri != rf {
                    if rf < ri {
                        parent[ri] = rf;
                    } else {
                        parent[rf] = ri;
                    }
                    comp_cnt -= 1;
                }
            } else if stack_vars_len < stack_vars.len() {
                stack_vars[stack_vars_len] = (v, i);
                stack_vars_len += 1;
            } else {
                heap_vars.push((v, i));
            }
        });
        if comp_cnt <= 1 {
            return Vec::new();
        }
    }
    if comp_cnt <= 1 {
        return Vec::new();
    }

    let mut root_to_slot: [usize; 16] = [usize::MAX; 16];
    let mut heap_slots: Vec<usize> = Vec::new();
    let slots: &mut [usize] = if m <= root_to_slot.len() {
        &mut root_to_slot[..m]
    } else {
        heap_slots.resize(m, usize::MAX);
        &mut heap_slots
    };
    let mut out: Vec<(Vec<usize>, Vec<VarId>)> = Vec::with_capacity(comp_cnt);
    for i in 0..m {
        let r = find(parent, i);
        let slot = if slots[r] == usize::MAX {
            let s = out.len();
            slots[r] = s;
            out.push((Vec::new(), Vec::new()));
            s
        } else {
            slots[r]
        };
        out[slot].0.push(i);
    }
    for &(v, first) in stack_vars[..stack_vars_len].iter().chain(heap_vars.iter()) {
        let r = find(parent, first);
        out[slots[r]].1.push(v);
    }
    for (_, vs) in &mut out {
        vs.sort_unstable();
    }
    out
}

/// Extract top 4 Skolem-free ground or variable-disjoint non-ground split components from
/// live active clauses (`2..=6` literals). Prefers 1-literal ground equalities/atoms, then
/// variable-disjoint non-ground components `C_1(x̄_1)` (`1..=3` lits, `0..=4` free vars).
pub(super) fn extract_split_candidates(
    arena: &ClauseArena,
    active: &[ActiveEntry],
    alive: &[bool],
    unit_lits: &UnitLitIndex,
    table: &SymMeta,
) -> Vec<SplitComponent> {
    type SplitScoreKey = (usize, usize, usize, bool, usize, usize);
    let mut scored: Vec<(SplitScoreKey, SplitComponent)> = Vec::new();
    for (slot, entry) in active.iter().enumerate() {
        if !alive[slot] || !(2..=6).contains(&entry.lit_len) {
            continue;
        }
        let cl = arena.get(entry.cid);
        let comps = partition_var_disjoint_components(&cl.lits);
        if comps.len() < 2 {
            continue;
        }
        for (idxs, vars) in comps {
            if idxs.len() > 3 || vars.len() > 4 {
                continue;
            }
            let comp_lits: Vec<FoLit> = idxs.iter().map(|&i| cl.lits[i].clone()).collect();
            if !comp_lits
                .iter()
                .all(|l| atom_is_skolem_free_ref_ctx(&l.atom, table))
            {
                continue;
            }
            if unit_lits.subsumes(&comp_lits, alive, None, table.ret_sorts()) {
                continue;
            }
            if comp_lits.len() == 1 && vars.is_empty() {
                let flipped = [FoLit {
                    positive: !comp_lits[0].positive,
                    atom: comp_lits[0].atom.clone(),
                }];
                if unit_lits.subsumes(&flipped, alive, None, table.ret_sorts()) {
                    continue;
                }
            }
            let w: usize = comp_lits.iter().map(FoLit::weight).sum();
            if w > 28 {
                continue;
            }
            let is_ground_eq = comp_lits.len() == 1
                && vars.is_empty()
                && matches!(comp_lits[0].atom, FoAtom::Eq(_, _));
            let tier = if comp_lits.len() == 1 && vars.is_empty() {
                0
            } else if comp_lits.len() == 1 {
                1
            } else {
                2
            };
            scored.push((
                (
                    tier,
                    comp_lits.len(),
                    cl.lits.len(),
                    !is_ground_eq,
                    cl.deriv_dist as usize,
                    w,
                ),
                SplitComponent {
                    lits: comp_lits,
                    vars,
                },
            ));
        }
    }
    scored.sort_by_key(|a| a.0);
    let mut seen_sigs: HashSet<Vec<FoLit>> = HashSet::new();
    let mut out = Vec::new();
    for (_, comp) in scored {
        let sig = if comp.lits.len() == 1 && comp.vars.is_empty() {
            vec![FoLit {
                positive: true,
                atom: comp.lits[0].atom.canonical_eq_key(),
            }]
        } else {
            clause_signature(&comp.lits)
        };
        if seen_sigs.insert(sig) {
            out.push(comp);
            if out.len() >= 4 {
                break;
            }
        }
    }
    out
}

fn term_is_ref_ctx_or_set_skolem(term: &FoTerm, table: &SymMeta, sk_count: &mut usize) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(sym, args) => {
            if table.is_skolem_free_term_sym(*sym) {
                args.iter()
                    .all(|a| term_is_ref_ctx_or_set_skolem(a, table, sk_count))
            } else if table.is_skolem(*sym)
                && table
                    .ret_sorts()
                    .get(sym.0 as usize)
                    .copied()
                    .unwrap_or(super::super::term::SORT_SET)
                    == super::super::term::SORT_SET
            {
                *sk_count += 1;
                *sk_count <= 4
            } else {
                false
            }
        }
    }
}

fn atom_is_skolem_abstractable(atom: &FoAtom, table: &SymMeta) -> bool {
    let mut sk_count = 0usize;
    let ok = match atom {
        FoAtom::Pred(sym, args) => {
            table.is_skolem_free_pred_sym(*sym)
                && args
                    .iter()
                    .all(|a| term_is_ref_ctx_or_set_skolem(a, table, &mut sk_count))
        }
        FoAtom::Eq(l, r) => {
            l != r
                && term_is_ref_ctx_or_set_skolem(l, table, &mut sk_count)
                && term_is_ref_ctx_or_set_skolem(r, table, &mut sk_count)
        }
    };
    ok && sk_count >= 1
}

fn replace_ground_skolem_in_term(
    term: &FoTerm,
    target: &FoTerm,
    replacement: &FoTerm,
    table: &SymMeta,
) -> (FoTerm, bool) {
    if term == target {
        return (replacement.clone(), true);
    }
    match term {
        FoTerm::Var(_) => (term.clone(), false),
        FoTerm::App(sym, args) => {
            if !table.is_skolem_free_term_sym(*sym) || args.is_empty() {
                return (term.clone(), false);
            }
            let mut changed = false;
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                let (na, ch) = replace_ground_skolem_in_term(a, target, replacement, table);
                changed |= ch;
                new_args.push(na);
            }
            if changed {
                (FoTerm::App(*sym, super::super::term::FoArgs::from_vec(new_args)), true)
            } else {
                (term.clone(), false)
            }
        }
    }
}

fn replace_ground_skolem_in_atom(
    atom: &FoAtom,
    target: &FoTerm,
    replacement: &FoTerm,
    table: &SymMeta,
) -> Option<FoAtom> {
    match atom {
        FoAtom::Pred(sym, args) => {
            if !table.is_skolem_free_pred_sym(*sym) {
                return None;
            }
            let mut changed = false;
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                let (na, ch) = replace_ground_skolem_in_term(a, target, replacement, table);
                changed |= ch;
                new_args.push(na);
            }
            changed.then(|| FoAtom::Pred(*sym, super::super::term::FoArgs::from_vec(new_args)))
        }
        FoAtom::Eq(l, r) => {
            let (nl, cl) = replace_ground_skolem_in_term(l, target, replacement, table);
            let (nr, cr) = replace_ground_skolem_in_term(r, target, replacement, table);
            (cl || cr).then(|| FoAtom::Eq(nl, nr))
        }
    }
}

fn is_set_skolem_app(term: &FoTerm, table: &SymMeta) -> bool {
    matches!(
        term,
        FoTerm::App(sym, _)
            if table.is_skolem(*sym)
                && table
                    .ret_sorts()
                    .get(sym.0 as usize)
                    .copied()
                    .unwrap_or(super::super::term::SORT_SET)
                    == super::super::term::SORT_SET
    )
}

/// Check whether `needle` appears at a free (non-Skolem-argument) position inside `haystack`:
/// stops at OTHER atomic Skolem applications `sk'(...)` so existential witnesses like
/// `sk_n = add(sk_m, add(sk_p(sk_n, sk_m), 1))` are recognized as non-circular while trivial
/// self-identities like `sk_n = add(sk_n, 0)` are rejected!
fn term_contains_free_skolem(haystack: &FoTerm, needle: &FoTerm, table: &SymMeta) -> bool {
    if haystack == needle {
        return true;
    }
    match haystack {
        FoTerm::Var(_) => false,
        FoTerm::App(sym, args) => {
            if !table.is_skolem_free_term_sym(*sym) {
                return false;
            }
            args.iter()
                .any(|a| term_contains_free_skolem(a, needle, table))
        }
    }
}

fn term_contains_ho_app(term: &FoTerm, table: &SymMeta) -> bool {
    let ho_app_by_sym = &table.ho_meta().ho_app_by_sym;
    if ho_app_by_sym.is_empty() {
        return false;
    }
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(sym, args) => {
            if ho_app_by_sym.contains_key(sym) {
                return true;
            }
            if !table.is_skolem_free_term_sym(*sym) {
                return false;
            }
            args.iter().any(|a| term_contains_ho_app(a, table))
        }
    }
}

fn is_compound_witness_rhs(sk: &FoTerm, term: &FoTerm, table: &SymMeta) -> bool {
    let FoTerm::App(sym, args) = term else {
        return false;
    };
    if args.is_empty()
        || !table.is_skolem_free_term_sym(*sym)
        || term.weight() > 22
        || term_contains_free_skolem(term, sk, table)
        || term_contains_ho_app(term, table)
    {
        return false;
    }
    let mut sk_count = 0usize;
    term_is_ref_ctx_or_set_skolem(term, table, &mut sk_count) && sk_count >= 1
}

fn collect_atom_skolems_and_anchors(
    atom: &FoAtom,
    table: &SymMeta,
    skolems: &mut Vec<FoTerm>,
    anchors: &mut Vec<FoTerm>,
) {
    fn walk(
        t: &FoTerm,
        table: &SymMeta,
        skolems: &mut Vec<FoTerm>,
        anchors: &mut Vec<FoTerm>,
    ) {
        let FoTerm::App(sym, args) = t else {
            return;
        };
        if table.is_skolem(*sym) {
            if !skolems.contains(t) {
                skolems.push(t.clone());
            }
            if anchors.len() < 8 && !anchors.contains(t) {
                anchors.push(t.clone());
            }
            return;
        }
        if args.is_empty() {
            if !table.is_fool_const(*sym)
                && table.is_skolem_free_term_sym(*sym)
                && anchors.len() < 8
                && !anchors.contains(t)
            {
                anchors.push(t.clone());
            }
            return;
        }
        for a in args {
            walk(a, table, skolems, anchors);
        }
    }
    match atom {
        FoAtom::Pred(_, args) => {
            for a in args {
                walk(a, table, skolems, anchors);
            }
        }
        FoAtom::Eq(l, r) => {
            walk(l, table, skolems, anchors);
            walk(r, table, skolems, anchors);
        }
    }
}

/// Extract up to 8 Skolem-free unconditional active ground conjecture-connected negative unit
/// literals (`¬P(t̄)` / `s ≠ t`) PLUS up to 12 short derived/witness-expanded ground negative
/// unit literals containing `SORT_SET` Skolem witnesses that can be abstracted into closed
/// `λx:Set. ∀ȳ:Set. Φ(x, ȳ)` predicates in `ref_ctx`, each paired with up to 3 active ground
/// unit hypotheses sharing a Skolem/constant anchor for hypothesis-strengthened induction.
pub(super) fn extract_demod_goal_lits(
    arena: &ClauseArena,
    active: &[ActiveEntry],
    alive: &[bool],
    table: &SymMeta,
    unconditional: impl Fn(ClauseId) -> bool,
) -> Vec<super::DemodGoalCluster> {
    let mut scored_sf: Vec<((bool, u8, usize), FoLit)> = Vec::new();
    let mut scored_sk: Vec<((bool, bool, bool, u8, usize), FoLit)> = Vec::new();
    // Collect active ground positive witness equalities `sk = C(..., sk', ...)` where `sk` is a
    // `SORT_SET` Skolem term and `rhs` is a compound recursive/constructor term containing a
    // Skolem witness. Reduction orderings orient `C(..., sk', ...) -> sk` backwards (subterm
    // property), so one-step expansion `sk := rhs` into active ground negative units recovers
    // recursive induction patterns (e.g. `¬lt(f(m), f(SUC(m + p)))` from `sk_n = SUC(m + sk_p)`).
    let mut witness_eqs: Vec<((bool, u8, usize), FoTerm, FoTerm)> = Vec::new();
    let mut neg_ground_units: Vec<(bool, bool, bool, u8, &FoLit)> = Vec::new();
    // Active ground unit hypotheses (`deriv_dist <= 3`, `weight <= 28`) for Pillar D2
    // hypothesis-strengthened induction: `(prio, is_uncond, lit, skolems, anchors)`.
    let mut active_hyps: Vec<((bool, bool, bool, u8, usize), bool, FoLit, Vec<FoTerm>, Vec<FoTerm>)> =
        Vec::new();
    let ho_app_by_sym = &table.ho_meta().ho_app_by_sym;
    let is_ho_app_term = |t: &FoTerm| -> bool {
        matches!(t, FoTerm::App(sym, _) if ho_app_by_sym.contains_key(sym))
    };

    for (slot, entry) in active.iter().enumerate() {
        if !alive[slot] || entry.lit_len != 1 {
            continue;
        }
        let cl = arena.get(entry.cid);
        if cl.deriv_dist > 4 {
            continue;
        }
        let lit = &cl.lits[0];
        if !lit.atom.is_ground() {
            continue;
        }
        let w = lit.weight();
        let is_uncond = unconditional(entry.cid);
        let is_unary_pos_guard =
            lit.positive && matches!(&lit.atom, FoAtom::Pred(_, a) if a.len() == 1);
        if (cl.deriv_dist <= 3 || (cl.age == 0 && is_unary_pos_guard))
            && w <= 28
            && (atom_is_skolem_free_ref_ctx(&lit.atom, table)
                || atom_is_skolem_abstractable(&lit.atom, table))
        {
            let mut h_sk = Vec::new();
            let mut h_anc = Vec::new();
            collect_atom_skolems_and_anchors(&lit.atom, table, &mut h_sk, &mut h_anc);
            if !h_anc.is_empty() {
                let not_unary_guard = !is_unary_pos_guard;
                let not_pos_pred = !(lit.positive && matches!(&lit.atom, FoAtom::Pred(_, _)));
                let eff_dist = if cl.age == 0 && is_unary_pos_guard {
                    0
                } else {
                    cl.deriv_dist
                };
                active_hyps.push((
                    (!is_uncond, not_unary_guard, not_pos_pred, eff_dist, w),
                    is_uncond,
                    lit.clone(),
                    h_sk,
                    h_anc,
                ));
            }
        }
        if lit.positive {
            if let FoAtom::Eq(l, r) = &lit.atom {
                if l != r && w <= 30 {
                    if is_set_skolem_app(l, table) && is_compound_witness_rhs(l, r, table) {
                        witness_eqs.push((
                            (is_ho_app_term(r), cl.deriv_dist, r.weight()),
                            l.clone(),
                            r.clone(),
                        ));
                    } else if is_set_skolem_app(r, table) && is_compound_witness_rhs(r, l, table) {
                        witness_eqs.push((
                            (is_ho_app_term(l), cl.deriv_dist, l.weight()),
                            r.clone(),
                            l.clone(),
                        ));
                    }
                }
            }
            continue;
        }
        let is_eq_lit = matches!(lit.atom, FoAtom::Eq(_, _));
        let is_derived = cl.age > 0
            || !matches!(cl.origin, super::super::calculus::StepOrigin::Input(_));
        if is_uncond && cl.deriv_dist <= 3 && w <= 48 && atom_is_skolem_free_ref_ctx(&lit.atom, table)
        {
            scored_sf.push(((cl.age == 0, cl.deriv_dist, w), lit.clone()));
        } else if w <= 20 && atom_is_skolem_abstractable(&lit.atom, table) {
            neg_ground_units.push((!is_uncond, is_eq_lit, is_derived, cl.deriv_dist, lit));
            if is_derived {
                scored_sk.push(((true, is_eq_lit, !is_uncond, cl.deriv_dist, w), lit.clone()));
            }
        } else if is_derived && w <= 24 && atom_is_skolem_abstractable(&lit.atom, table) {
            scored_sk.push(((true, is_eq_lit, !is_uncond, cl.deriv_dist, w), lit.clone()));
        }
    }
    if !witness_eqs.is_empty() && !neg_ground_units.is_empty() {
        witness_eqs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
        witness_eqs.dedup_by(|a, b| a.1 == b.1 && a.2 == b.2);
        witness_eqs.truncate(24);
        neg_ground_units.sort_by_key(|&(not_uncond, is_eq, not_input, dist, lit)| {
            (not_uncond, is_eq, not_input, dist, lit.weight())
        });
        for &(not_uncond, is_eq, _, dist, lit) in neg_ground_units.iter().take(48) {
            for (_, sk, rhs) in &witness_eqs {
                if let Some(exp_atom) = replace_ground_skolem_in_atom(&lit.atom, sk, rhs, table) {
                    let exp_lit = FoLit {
                        positive: false,
                        atom: exp_atom,
                    };
                    let exp_w = exp_lit.weight();
                    if exp_w <= 34 && atom_is_skolem_abstractable(&exp_lit.atom, table) {
                        scored_sk.push(((false, is_eq, not_uncond, dist, exp_w), exp_lit));
                    }
                }
            }
        }
    }

    scored_sf.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    scored_sk.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut seen: HashSet<FoLit> = HashSet::new();
    let mut goal_lits: Vec<FoLit> = Vec::new();
    for (_, lit) in scored_sf {
        let key = FoLit {
            positive: lit.positive,
            atom: lit.atom.canonical_eq_key(),
        };
        if seen.insert(key) {
            goal_lits.push(lit);
            if goal_lits.len() >= 8 {
                break;
            }
        }
    }
    let mut sk_added = 0usize;
    let mut raw_sk_added = 0usize;
    for (key_prio, lit) in scored_sk {
        let is_raw = key_prio.0;
        if is_raw && raw_sk_added >= 4 {
            continue;
        }
        let key = FoLit {
            positive: lit.positive,
            atom: lit.atom.canonical_eq_key(),
        };
        if seen.insert(key) {
            goal_lits.push(lit);
            sk_added += 1;
            if is_raw {
                raw_sk_added += 1;
            }
            if sk_added >= 12 {
                break;
            }
        }
    }

    // Deduplicate and rank active ground unit hypotheses, then pair each extracted goal
    // with up to 3 anchor-sharing, Skolem-closed active unit hypotheses.
    active_hyps.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.2.cmp(&b.2)));
    let mut seen_hyps: HashSet<FoLit> = HashSet::new();
    let mut dedup_hyps: Vec<(bool, FoLit, Vec<FoTerm>, Vec<FoTerm>)> = Vec::new();
    for (_, is_uncond, h_lit, h_sk, h_anc) in active_hyps {
        let h_key = FoLit {
            positive: h_lit.positive,
            atom: h_lit.atom.canonical_eq_key(),
        };
        if seen_hyps.insert(h_key) {
            dedup_hyps.push((is_uncond, h_lit, h_sk, h_anc));
            if dedup_hyps.len() >= 48 {
                break;
            }
        }
    }

    let mut out = Vec::with_capacity(goal_lits.len());
    for goal in goal_lits {
        let mut g_sk = Vec::new();
        let mut g_anc = Vec::new();
        collect_atom_skolems_and_anchors(&goal.atom, table, &mut g_sk, &mut g_anc);
        let g_atom_key = goal.atom.canonical_eq_key();
        let mut paired = Vec::new();
        if !g_anc.is_empty() {
            for (h_uncond, h_lit, h_sk, h_anc) in &dedup_hyps {
                if paired.len() >= 3 {
                    break;
                }
                if h_lit.atom.canonical_eq_key() == g_atom_key {
                    continue;
                }
                if !h_anc.iter().any(|a| g_anc.contains(a)) {
                    continue;
                }
                // Enforce Skolem closure: hypothesis must never introduce a Skolem not in `goal`.
                if !h_sk.iter().all(|sk| g_sk.contains(sk)) {
                    continue;
                }
                if g_sk.is_empty()
                    && (!*h_uncond || !atom_is_skolem_free_ref_ctx(&h_lit.atom, table))
                {
                    continue;
                }
                paired.push(h_lit.clone());
            }
        }
        out.push(super::DemodGoalCluster { goal, hyps: paired });
    }
    out
}
