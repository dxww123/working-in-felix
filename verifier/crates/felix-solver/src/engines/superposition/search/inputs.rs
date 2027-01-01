//! Input filtering, SInE relevance, goal aliases and per-pass size limits.

use super::super::calculus::subsumes_lits;
use super::super::cnf::{CnfStep, InputClauseMeta, InputSource, RawInputClause};
use super::super::term::{FoAtom, FoLit, FoTerm, SymId, SymMeta, SymTable, VarId};
use super::index::{collect_clause_syms, collect_term_syms};
use super::{StrategySpec, DISCONNECTED_DIST, MAX_CLAUSE_WEIGHT, MAX_RETAINED_LITERAL_COUNT};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// Exact refutation-complete pure-literal elimination on input clauses:
/// iteratively drops any clause containing an uninterpreted predicate symbol that
/// appears with only ONE polarity across all surviving clauses (zero reconstruction
/// overhead!). Interpreted higher-order/Boolean predicates (`HoApp`, `PropTrue`) are
/// NEVER eliminated as pure literals because their variable heads can be instantiated
/// to `λz̄. ⊤` / `λz̄. ⊥` (e.g. `∀P. H P → P a`, `∀Q. H Q ⊢ ⊥`).
pub(in crate::engines::superposition) fn prune_pure_literal_clauses(
    inputs: &[RawInputClause],
    num_syms: usize,
    is_interpreted_pred: impl Fn(SymId) -> bool,
) -> Vec<usize> {
    let mut keep = vec![true; inputs.len()];
    let mut pos_cnt = vec![0u32; num_syms];
    let mut neg_cnt = vec![0u32; num_syms];
    for _ in 0..8 {
        pos_cnt.fill(0);
        neg_cnt.fill(0);
        for (idx, inp) in inputs.iter().enumerate() {
            if !keep[idx] {
                continue;
            }
            for lit in &inp.lits {
                if let FoAtom::Pred(p, _) = &lit.atom {
                    if let Some(c) = if lit.positive {
                        pos_cnt.get_mut(p.0 as usize)
                    } else {
                        neg_cnt.get_mut(p.0 as usize)
                    } {
                        *c = c.saturating_add(1);
                    }
                }
            }
        }
        let mut changed = false;
        for (idx, inp) in inputs.iter().enumerate() {
            if !keep[idx] || inp.lits.is_empty() {
                continue;
            }
            let has_pure = inp.lits.iter().any(|lit| {
                if let FoAtom::Pred(p, _) = &lit.atom {
                    if is_interpreted_pred(*p) {
                        return false;
                    }
                    let i = p.0 as usize;
                    let opp = if lit.positive {
                        neg_cnt.get(i).copied().unwrap_or(0)
                    } else {
                        pos_cnt.get(i).copied().unwrap_or(0)
                    };
                    opp == 0
                } else {
                    false
                }
            });
            if has_pure {
                keep[idx] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    keep.into_iter()
        .enumerate()
        .filter_map(|(i, k)| k.then_some(i))
        .collect()
}

#[inline]
fn unit_bucket_key(lit: &FoLit) -> (bool, Option<SymId>, Option<SymId>) {
    match &lit.atom {
        FoAtom::Pred(p, _) => (lit.positive, Some(*p), None),
        FoAtom::Eq(l, r) => match (l, r) {
            (FoTerm::App(s1, _), FoTerm::App(s2, _)) => {
                let (lo, hi) = if s1 <= s2 { (*s1, *s2) } else { (*s2, *s1) };
                (lit.positive, Some(lo), Some(hi))
            }
            _ => (lit.positive, None, None),
        },
    }
}

fn term_sym_mask_acc(term: &FoTerm, mask: &mut u64) {
    if let FoTerm::App(sym, args) = term {
        *mask |= 1u64 << (sym.0 & 63);
        for a in args {
            term_sym_mask_acc(a, mask);
        }
    }
}

/// 64-bit bloom mask of all function/constant symbols occurring inside `lit`'s arguments,
/// enabling an O(1) bitwise pre-filter `(general_mask & !inst_mask) != 0` before `subsumes_lits`.
#[inline]
fn unit_term_sym_mask(lit: &FoLit) -> u64 {
    let mut mask = 0u64;
    match &lit.atom {
        FoAtom::Pred(_, args) => {
            for a in args {
                term_sym_mask_acc(a, &mut mask);
            }
        }
        FoAtom::Eq(l, r) => {
            term_sym_mask_acc(l, &mut mask);
            term_sym_mask_acc(r, &mut mask);
        }
    }
    mask
}

/// Exact refutation-complete input unit subsumption: drops any non-conjecture unit clause
/// subsumed by an earlier (conjecture or smaller/more general) surviving unit clause
/// (e.g., duplicate polymorphic HOL4/Isabelle `reserved_arity` or `TRUTH` instances).
/// Returns `(surviving, work_units)` so the caller can bill `BudgetTracker`.
pub(in crate::engines::superposition) fn prune_subsumed_input_units(
    inputs: &[RawInputClause],
    surviving: Vec<usize>,
    sym_sorts: &[u16],
) -> (Vec<usize>, usize) {
    type BucketEntry = (bool, usize, usize, u64); // (is_non_conj, weight, idx, sym_mask)
    let mut by_key: HashMap<(bool, Option<SymId>, Option<SymId>), Vec<BucketEntry>> =
        HashMap::new();
    let mut unit_count = 0usize;
    for &idx in &surviving {
        if let [unit] = inputs[idx].lits.as_slice() {
            let key = unit_bucket_key(unit);
            let sym_mask = unit_term_sym_mask(unit);
            let w = unit.weight();
            by_key
                .entry(key)
                .or_default()
                .push((!inputs[idx].meta.is_conjecture, w, idx, sym_mask));
            unit_count += 1;
        }
    }
    if unit_count < 2 {
        return (surviving, 0);
    }
    let mut work_ops = unit_count;
    let mut dropped = vec![false; inputs.len()];
    let mut any_dropped = false;

    // Process wildcard variable-side equality buckets `(pos, None, None)` first so their
    // surviving general units (e.g. `X = Y` or `f(X) = Y`) can also subsume typed-head buckets.
    let mut wild_kept: [Vec<(usize, usize, u64)>; 2] = [Vec::new(), Vec::new()];
    for pos in [false, true] {
        if let Some(mut bucket) = by_key.remove(&(pos, None, None)) {
            bucket.sort_unstable_by_key(|&(nc, w, idx, _)| (nc, w, idx));
            let kept = &mut wild_kept[usize::from(pos)];
            for (is_non_conj, w, idx, mask) in bucket {
                if is_non_conj {
                    let mut checked = 0usize;
                    let mut is_sub = false;
                    for &(k_idx, k_w, k_mask) in kept.iter().take(256) {
                        if k_w > w || (k_mask & !mask) != 0 {
                            continue;
                        }
                        checked += 1;
                        work_ops += 1;
                        if subsumes_lits(&inputs[k_idx].lits, &inputs[idx].lits, sym_sorts) {
                            is_sub = true;
                            break;
                        }
                        if checked >= 16 {
                            break;
                        }
                    }
                    if is_sub {
                        dropped[idx] = true;
                        any_dropped = true;
                        continue;
                    }
                }
                kept.push((idx, w, mask));
            }
        }
    }

    for ((pos, _, s2), mut bucket) in by_key {
        let wild = if s2.is_some() {
            wild_kept[usize::from(pos)].as_slice()
        } else {
            &[]
        };
        if bucket.len() < 2 && wild.is_empty() {
            continue;
        }
        bucket.sort_unstable_by_key(|&(nc, w, idx, _)| (nc, w, idx));
        let mut kept: Vec<(usize, usize, u64)> = Vec::with_capacity(bucket.len());
        for (is_non_conj, w, idx, mask) in bucket {
            if is_non_conj {
                let mut checked = 0usize;
                let mut is_sub = false;
                for &(k_idx, k_w, k_mask) in wild.iter().take(16).chain(kept.iter().take(256)) {
                    if k_w > w || (k_mask & !mask) != 0 {
                        continue;
                    }
                    checked += 1;
                    work_ops += 1;
                    if subsumes_lits(&inputs[k_idx].lits, &inputs[idx].lits, sym_sorts) {
                        is_sub = true;
                        break;
                    }
                    if checked >= 16 {
                        break;
                    }
                }
                if is_sub {
                    dropped[idx] = true;
                    any_dropped = true;
                    continue;
                }
            }
            kept.push((idx, w, mask));
        }
    }
    let work_units = work_ops / 64;
    if !any_dropped {
        return (surviving, work_units);
    }
    (
        surviving
            .into_iter()
            .filter(|&idx| !dropped[idx])
            .collect(),
        work_units,
    )
}

fn is_nested_orphan_const_unit_eq(
    lits: &[FoLit],
    is_orphan_const: &[bool],
    side_syms: &mut Vec<SymId>,
    other_syms: &mut Vec<SymId>,
) -> bool {
    let [FoLit {
        positive: true,
        atom: FoAtom::Eq(lhs, rhs),
    }] = lits
    else {
        return false;
    };
    for (base, expanded) in [(lhs, rhs), (rhs, lhs)] {
        if !matches!(base, FoTerm::App(_, args) if !args.is_empty()) {
            continue;
        }
        if !matches!(expanded, FoTerm::App(_, args) if !args.is_empty()) {
            continue;
        }
        if expanded.weight() <= base.weight() {
            continue;
        }
        side_syms.clear();
        collect_term_syms(expanded, side_syms);
        if !side_syms
            .iter()
            .any(|s| is_orphan_const.get(s.0 as usize).copied().unwrap_or(false))
        {
            continue;
        }
        other_syms.clear();
        collect_term_syms(base, other_syms);
        let has_exclusive_orphan = side_syms.iter().any(|s| {
            is_orphan_const.get(s.0 as usize).copied().unwrap_or(false) && !other_syms.contains(s)
        });
        if !has_exclusive_orphan {
            continue;
        }
        let mut base_vars = BTreeSet::<VarId>::new();
        let mut exp_vars = BTreeSet::<VarId>::new();
        base.collect_vars(&mut base_vars);
        expanded.collect_vars(&mut exp_vars);
        if base_vars == exp_vars {
            return true;
        }
    }
    false
}

/// Prune input clauses containing an orphan non-Skolem function symbol (`arity >= 1`)
/// that never appears in any conjecture clause and appears in only ONE non-conjecture
/// source formula, or a positive unit equality `base = expanded[c0]` whose strictly
/// heavier compound side introduces a 1-source non-conjecture 0-ary constant `c0`
/// without erasing any variable of `base` (e.g., unused HOL4 `reserved_arity` axioms).
/// Returns `(surviving_indices, pruned_any)`.
pub(in crate::engines::superposition) fn prune_unused_func_clauses(
    inputs: &[RawInputClause],
    initial: Vec<usize>,
    table: &SymMeta,
) -> (Vec<usize>, bool) {
    let n = table.len();
    // Only prune orphan functions when there is a real explicit conjecture (`InputSource::Hyp`),
    // NOT when `is_conjecture` was heuristically inferred from all-negative clauses on pure CNF
    // (where a positive witness clause `P(f(a))` could otherwise be mistaken for an orphan axiom!).
    let has_explicit_conj = initial.iter().any(|&i| {
        inputs[i].meta.is_conjecture
            && matches!(
                inputs[i].meta.root_source,
                InputSource::Hyp(_) | InputSource::HypConj(_, _)
            )
    });
    if !has_explicit_conj {
        return (initial, false);
    }

    let mut cur = initial;
    let mut pruned_any = false;
    let mut buf = Vec::new();
    let mut term_syms = Vec::new();
    let mut side_syms = Vec::new();
    let mut other_syms = Vec::new();

    for _ in 0..4 {
        // Track for each symbol: appears in conjecture, and distinct non-Tseitin source formulas.
        let mut in_conj = vec![false; n];
        let mut pred_sym = vec![false; n];
        // Map each symbol to its first seen `InputSource` (or `None` if >= 2 distinct sources),
        // plus surviving clause count so multi-clause conjunctive `InputSource`s never falsely
        // look like single-clause 0-ary orphans.
        let mut first_src: Vec<Option<InputSource>> = vec![None; n];
        let mut multi_src = vec![false; n];
        let mut clause_occ = vec![0u32; n];

        for &idx in &cur {
            let inp = &inputs[idx];
            let src = inp.meta.source;
            buf.clear();
            for l in &inp.lits {
                match &l.atom {
                    FoAtom::Pred(p, args) => {
                        if let Some(slot) = pred_sym.get_mut(p.0 as usize) {
                            *slot = true;
                        }
                        for a in args {
                            collect_term_syms(a, &mut buf);
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        collect_term_syms(l, &mut buf);
                        collect_term_syms(r, &mut buf);
                    }
                }
            }
            buf.sort_unstable();
            buf.dedup();
            for &s in &buf {
                let si = s.0 as usize;
                if si >= n {
                    continue;
                }
                clause_occ[si] = clause_occ[si].saturating_add(1);
                if inp.meta.is_conjecture {
                    in_conj[si] = true;
                }
                // Tseitin, GeneralSplitComp, AliasDef, and HOL βη-bridge clauses share symbols with
                // their defining terms; conservatively treat them as multi-source so orphan pruning
                // never drops a valid Tseitin definition, split component, or HOL bridge!
                if matches!(
                    src,
                    InputSource::TseitinPos(_)
                        | InputSource::TseitinNeg(_)
                        | InputSource::GeneralSplitComp
                        | InputSource::AliasDef
                        | InputSource::BetaBridgePos(_)
                        | InputSource::BetaBridgeNeg(_)
                ) {
                    multi_src[si] = true;
                } else {
                    match first_src[si] {
                        None => first_src[si] = Some(src),
                        Some(prev) if prev != src => multi_src[si] = true,
                        _ => {}
                    }
                }
            }
        }

        let mut is_orphan_func = vec![false; n];
        let mut is_orphan_const = vec![false; n];
        let mut any_orphan_func = false;
        let mut any_orphan_const = false;
        for si in 0..n {
            let sym = SymId(si as u32);
            if table.is_default_sym(sym)
                || table.is_structural(sym)
                || table.is_skolem(sym)
                || table.is_fool_const(sym)
                || pred_sym[si]
            {
                continue;
            }
            if !in_conj[si] && first_src[si].is_some() && !multi_src[si] {
                if table.arity(sym) >= 1 {
                    is_orphan_func[si] = true;
                    any_orphan_func = true;
                } else if clause_occ[si] == 1 {
                    is_orphan_const[si] = true;
                    any_orphan_const = true;
                }
            }
        }
        if !any_orphan_func && !any_orphan_const {
            break;
        }

        let mut next = Vec::with_capacity(cur.len());
        let mut dropped_this_round = false;
        for &idx in &cur {
            let inp = &inputs[idx];
            if inp.meta.is_conjecture
                || matches!(
                    inp.meta.source,
                    InputSource::GeneralSplitComp
                        | InputSource::AliasDef
                        | InputSource::BetaBridgePos(_)
                        | InputSource::BetaBridgeNeg(_)
                )
            {
                next.push(idx);
                continue;
            }
            if any_orphan_const
                && is_nested_orphan_const_unit_eq(
                    &inp.lits,
                    &is_orphan_const,
                    &mut side_syms,
                    &mut other_syms,
                )
            {
                dropped_this_round = true;
                pruned_any = true;
                continue;
            }
            if !any_orphan_func {
                next.push(idx);
                continue;
            }
            term_syms.clear();
            for l in &inp.lits {
                match &l.atom {
                    FoAtom::Pred(_, args) => {
                        for a in args {
                            collect_term_syms(a, &mut term_syms);
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        collect_term_syms(l, &mut term_syms);
                        collect_term_syms(r, &mut term_syms);
                    }
                }
            }
            let has_orphan = term_syms
                .iter()
                .any(|s| is_orphan_func.get(s.0 as usize).copied().unwrap_or(false));
            // Do not drop an axiom that defines/connects a used non-orphan function symbol
            // (`arity >= 1`) via an orphan helper function (e.g., `g_used(x) = g_helper(x)`).
            let has_connected_other = has_orphan
                && term_syms.iter().any(|&s| {
                    let si = s.0 as usize;
                    table.arity(s) >= 1
                        && !table.is_default_sym(s)
                        && !table.is_structural(s)
                        && !table.is_skolem(s)
                        && !pred_sym.get(si).copied().unwrap_or(false)
                        && !is_orphan_func.get(si).copied().unwrap_or(false)
                        && (in_conj.get(si).copied().unwrap_or(false)
                            || multi_src.get(si).copied().unwrap_or(false))
                });
            if has_orphan && !has_connected_other {
                dropped_this_round = true;
                pruned_any = true;
            } else {
                next.push(idx);
            }
        }
        cur = next;
        if !dropped_this_round {
            break;
        }
    }
    (cur, pruned_any)
}

/// Detect hand-Skolemized / opaque witness function symbols (`arity 1..=3`, non-Skolem,
/// non-structural, non-default, non-alias, Skolem-free) that:
/// 1. never occur as predicate heads or top-level equality LHS/RHS heads,
/// 2. occur in `1..=4` surviving clauses,
/// 3. occur in at least one non-conjecture non-unit clause `C` (`len >= 2`) strictly with
///    distinct bare variable arguments whose variables equal `vars(C)` and alongside at least
///    one literal not mentioning `f` (e.g. NBG `not_subclass_element(X, Y)`, `regular(X)`,
///    `not_homomorphism1/2(Xh, Xf1, Xf2)`, ZFC extensionality witnesses).
///
/// 100% general (zero symbol names): used by SInE to avoid witness functions starving axiom
/// triggers and by Tier-2/3 `DynamicAlias` to alias heavy ground witness terms `f(A, B) = d`.
pub(in crate::engines::superposition) fn detect_opaque_witness_heads(
    inputs: &[RawInputClause],
    indices: Option<&[usize]>,
    table: &SymMeta,
) -> Vec<bool> {
    let n = table.len();
    if n == 0 {
        return Vec::new();
    }
    let mut disqualified = vec![false; n];
    let mut clause_occ = vec![0u32; n];
    let mut has_witness_clause = vec![false; n];

    for i in 0..n {
        let s = SymId(i as u32);
        let ar = table.arity(s);
        if !(1..=3).contains(&ar)
            || table.is_default_sym(s)
            || table.is_structural(s)
            || table.is_skolem(s)
            || table.is_tseitin(s)
            || table.is_alias(s)
            || !table.is_skolem_free_term_sym(s)
        {
            disqualified[i] = true;
        }
    }

    let mut term_syms = Vec::new();
    let mut clause_vars = BTreeSet::new();
    let count = indices.map_or(inputs.len(), |ixs| ixs.len());
    for pos in 0..count {
        let inp = &inputs[indices.map_or(pos, |ixs| ixs[pos])];
        term_syms.clear();
        for lit in &inp.lits {
            match &lit.atom {
                FoAtom::Pred(p, args) => {
                    if let Some(d) = disqualified.get_mut(p.0 as usize) {
                        *d = true;
                    }
                    for a in args {
                        collect_term_syms(a, &mut term_syms);
                    }
                }
                FoAtom::Eq(l, r) => {
                    if let FoTerm::App(s, _) = l {
                        if let Some(d) = disqualified.get_mut(s.0 as usize) {
                            *d = true;
                        }
                    }
                    if let FoTerm::App(s, _) = r {
                        if let Some(d) = disqualified.get_mut(s.0 as usize) {
                            *d = true;
                        }
                    }
                    collect_term_syms(l, &mut term_syms);
                    collect_term_syms(r, &mut term_syms);
                }
            }
        }
        term_syms.sort_unstable();
        term_syms.dedup();
        let mut cands_here = Vec::new();
        for &s in &term_syms {
            let si = s.0 as usize;
            if si < n && !disqualified[si] {
                if !inp.meta.is_conjecture && inp.lits.len() >= 2 {
                    clause_occ[si] = clause_occ[si].saturating_add(1);
                    if clause_occ[si] > 4 {
                        disqualified[si] = true;
                    } else {
                        cands_here.push(s);
                    }
                }
            }
        }
        if cands_here.is_empty() {
            continue;
        }
        clause_vars.clear();
        for lit in &inp.lits {
            lit.collect_vars(&mut clause_vars);
        }
        for s in cands_here {
            let ar = table.arity(s);
            if clause_vars.len() != ar {
                continue;
            }
            let mut all_bare_distinct = true;
            let mut has_lit_without_s = false;
            fn check_term(
                t: &FoTerm,
                target: SymId,
                ar: usize,
                all_ok: &mut bool,
                found: &mut bool,
            ) {
                if !*all_ok {
                    return;
                }
                if let FoTerm::App(f, args) = t {
                    if *f == target {
                        *found = true;
                        if args.len() != ar {
                            *all_ok = false;
                            return;
                        }
                        for (i, a) in args.iter().enumerate() {
                            let FoTerm::Var(vi) = a else {
                                *all_ok = false;
                                return;
                            };
                            if args[..i].iter().any(|prev| matches!(prev, FoTerm::Var(vj) if vj == vi)) {
                                *all_ok = false;
                                return;
                            }
                        }
                    }
                    for a in args {
                        check_term(a, target, ar, all_ok, found);
                    }
                }
            }
            for lit in &inp.lits {
                let mut lit_has_s = false;
                match &lit.atom {
                    FoAtom::Pred(_, args) => {
                        for a in args {
                            check_term(a, s, ar, &mut all_bare_distinct, &mut lit_has_s);
                        }
                    }
                    FoAtom::Eq(l, r) => {
                        check_term(l, s, ar, &mut all_bare_distinct, &mut lit_has_s);
                        check_term(r, s, ar, &mut all_bare_distinct, &mut lit_has_s);
                    }
                }
                if !lit_has_s {
                    has_lit_without_s = true;
                }
                if !all_bare_distinct {
                    break;
                }
            }
            if all_bare_distinct && has_lit_without_s {
                has_witness_clause[s.0 as usize] = true;
            }
        }
    }

    let mut out = vec![false; n];
    let mut any = false;
    for i in 0..n {
        if !disqualified[i] && has_witness_clause[i] && (1..=4).contains(&clause_occ[i]) {
            out[i] = true;
            any = true;
        }
    }
    if any {
        out
    } else {
        Vec::new()
    }
}

fn is_bare_distinct_var_app(term: &FoTerm, table: &SymMeta) -> Option<SymId> {
    let FoTerm::App(sym, args) = term else {
        return None;
    };
    if args.is_empty()
        || table.is_default_sym(*sym)
        || table.is_structural(*sym)
        || table.is_skolem(*sym)
        || table.is_tseitin(*sym)
        || table.is_alias(*sym)
    {
        return None;
    }
    for (i, a) in args.iter().enumerate() {
        let FoTerm::Var(vi) = a else {
            return None;
        };
        if args[..i]
            .iter()
            .any(|prev| matches!(prev, FoTerm::Var(vj) if vj == vi))
        {
            return None;
        }
    }
    Some(*sym)
}

fn count_sym_in_term(term: &FoTerm, target: SymId) -> usize {
    match term {
        FoTerm::Var(_) => 0,
        FoTerm::App(s, args) => {
            usize::from(*s == target)
                + args
                    .iter()
                    .map(|a| count_sym_in_term(a, target))
                    .sum::<usize>()
        }
    }
}

fn count_sym_in_lits(lits: &[FoLit], target: SymId) -> usize {
    lits.iter()
        .map(|l| match &l.atom {
            FoAtom::Pred(p, args) => {
                usize::from(*p == target)
                    + args
                        .iter()
                        .map(|a| count_sym_in_term(a, target))
                        .sum::<usize>()
            }
            FoAtom::Eq(l, r) => count_sym_in_term(l, target) + count_sym_in_term(r, target),
        })
        .sum()
}

fn collect_clause_defined_heads(lits: &[FoLit], table: &SymMeta, out: &mut Vec<SymId>) {
    if let [FoLit {
        positive: true,
        atom: FoAtom::Eq(l, r),
    }] = lits
    {
        if let Some(f) = is_bare_distinct_var_app(l, table) {
            if count_sym_in_term(r, f) == 0 {
                out.push(f);
            }
        }
        if let Some(f) = is_bare_distinct_var_app(r, table) {
            if count_sym_in_term(l, f) == 0 {
                out.push(f);
            }
        }
        return;
    }
    if !(2..=4).contains(&lits.len()) {
        return;
    }
    for lit in lits {
        if let FoAtom::Pred(_, args) = &lit.atom {
            for arg in args {
                if let Some(f) = is_bare_distinct_var_app(arg, table) {
                    if count_sym_in_lits(lits, f) == 1 {
                        out.push(f);
                    }
                }
            }
        }
    }
}

/// Compute formula-level SInE relevance levels for every surviving input clause (adapted from
/// `mrs-search::sine` & Vampire `ss=on`/`s2a=on`):
/// - Groups clauses by `meta.root_source` so multi-clause definitions & Tseitin defs stay atomic,
/// - Excludes synthetic Skolem, Tseitin, Alias, and `empty_set_sym` symbols from occurrence counts
///   so Skolemized definitions are never starved by `min_occ = 1` Skolem symbols!
/// - Returns `0` for conjecture clauses, `1..=max_depth` for SInE-triggered axioms,
///   and `DISCONNECTED_DIST` for untriggered axioms.
pub(in crate::engines::superposition) fn compute_sine_levels(
    inputs: &[RawInputClause],
    surviving: &[usize],
    table: &SymMeta,
    max_depth: u8,
    tol_tenths: u16,
    sgt_override: u32,
    vampire_sine: bool,
) -> Vec<u8> {
    let n_clauses = surviving.len();
    let n_syms = table.len();
    let mut levels = vec![DISCONNECTED_DIST; n_clauses];

    // Group surviving clauses by originating top-level formula (`root_source`).
    struct FormulaGroup {
        is_conjecture: bool,
        ext_sort: Option<u16>,
        members: Vec<usize>,
        syms: Vec<SymId>,
        defined_heads: Vec<SymId>,
    }
    let mut source_to_group: HashMap<InputSource, usize> = HashMap::new();
    let mut groups: Vec<FormulaGroup> = Vec::new();
    let mut tmp_syms: Vec<SymId> = Vec::new();
    let mut conj_eq_sorts: BTreeSet<u16> = BTreeSet::new();
    let ret_sorts = table.ret_sorts();

    for (pos, &idx) in surviving.iter().enumerate() {
        let inp = &inputs[idx];
        // Give each `AliasDef` (Twee alias or `HoApp` bridge) its own SInE group so independent
        // bridges never collapse into one mega-group pulling in the entire signature!
        let gid = if matches!(inp.meta.root_source, InputSource::AliasDef) {
            let g = groups.len();
            groups.push(FormulaGroup {
                is_conjecture: inp.meta.is_conjecture,
                ext_sort: None,
                members: Vec::new(),
                syms: Vec::new(),
                defined_heads: Vec::new(),
            });
            g
        } else {
            match source_to_group.get(&inp.meta.root_source) {
                Some(&g) => g,
                None => {
                    let g = groups.len();
                    source_to_group.insert(inp.meta.root_source, g);
                    groups.push(FormulaGroup {
                        is_conjecture: inp.meta.is_conjecture,
                        ext_sort: None,
                        members: Vec::new(),
                        syms: Vec::new(),
                        defined_heads: Vec::new(),
                    });
                    g
                }
            }
        };
        let grp = &mut groups[gid];
        grp.is_conjecture |= inp.meta.is_conjecture;
        if inp.meta.is_conjecture {
            for lit in &inp.lits {
                if let FoAtom::Eq(l, _) = &lit.atom {
                    let s = match l {
                        FoTerm::Var(v) => v.sort(),
                        FoTerm::App(sym, _) => ret_sorts.get(sym.0 as usize).copied().unwrap_or(0),
                    };
                    conj_eq_sorts.insert(s);
                }
            }
        } else {
            collect_clause_defined_heads(&inp.lits, table, &mut grp.defined_heads);
            if grp.ext_sort.is_none() {
                if let Some((ext_li, s)) = super::inferences::detect_extensionality_lit(&inp.lits) {
                    // Exclude constructor-injectivity clauses (`f(x) != f(y) | x = y`) so they do
                    // not crowd out the `<= 8` cap for genuine relational extensionality axioms.
                    let has_other_eq = inp
                        .lits
                        .iter()
                        .enumerate()
                        .any(|(li, l)| li != ext_li && matches!(l.atom, FoAtom::Eq(_, _)));
                    if !has_other_eq {
                        grp.ext_sort = Some(s);
                    }
                }
            }
        }
        grp.members.push(pos);
        tmp_syms.clear();
        collect_clause_syms(&inp.lits, &mut tmp_syms);
        for &s in &tmp_syms {
            if !table.is_default_sym(s)
                && !table.is_structural(s)
                && !table.is_skolem(s)
                && !table.is_tseitin(s)
                && !table.is_alias(s)
            {
                grp.syms.push(s);
            }
        }
    }

    let n_groups = groups.len();
    let mut group_levels = vec![DISCONNECTED_DIST; n_groups];
    let mut occ = vec![0u32; n_syms];
    let mut active_syms = vec![false; n_syms];
    let mut has_conj = false;

    for (gid, grp) in groups.iter_mut().enumerate() {
        grp.syms.sort_unstable();
        grp.syms.dedup();
        grp.defined_heads.sort_unstable();
        grp.defined_heads.dedup();
        if grp.is_conjecture {
            has_conj = true;
            group_levels[gid] = 0;
            for &s in &grp.syms {
                if let Some(slot) = active_syms.get_mut(s.0 as usize) {
                    *slot = true;
                }
            }
        } else {
            for &s in &grp.syms {
                if let Some(c) = occ.get_mut(s.0 as usize) {
                    *c = c.saturating_add(1);
                }
            }
        }
    }

    if !has_conj {
        levels.fill(0);
        return levels;
    }

    // Extensionality-aware SInE seeding: when a conjecture clause mentions equality of sort `s`,
    // seed compact extensionality axioms (`X = Y ∨ R` with `1..=4` symbols, e.g. NBG
    // `subclass_implies_equal`, set extensionality) at depth 1 and expand their symbols at
    // depth 2+, preventing SInE from disconnecting pure-equality goals from extensionality.
    let mut depth1_ext_syms: Vec<SymId> = Vec::new();
    if !conj_eq_sorts.is_empty() {
        let ext_gids: Vec<usize> = groups
            .iter()
            .enumerate()
            .filter_map(|(gid, grp)| {
                (group_levels[gid] != 0
                    && (1..=4).contains(&grp.syms.len())
                    && grp.ext_sort.is_some_and(|s| conj_eq_sorts.contains(&s)))
                .then_some(gid)
            })
            .collect();
        if (1..=8).contains(&ext_gids.len()) {
            for gid in ext_gids {
                group_levels[gid] = 1;
                depth1_ext_syms.extend_from_slice(&groups[gid].syms);
            }
        }
    }

    // Build trigger map: symbol `s` triggers non-conjecture formula group `gid`.
    // In true Vampire SInE mode (`vampire_sine == true`), the generality threshold is a
    // disjunction `occ[s] <= sgt || occ[s] * 10 <= min_occ * tol` so rare constants inside
    // a formula never prevent other low-frequency predicates from triggering it!
    let sgt = if sgt_override > 0 {
        sgt_override
    } else if vampire_sine {
        ((n_groups as u32) / 30).clamp(4, 16)
    } else {
        ((n_groups as u32) / 3).clamp(64, 256)
    };
    let opaque_witness = detect_opaque_witness_heads(inputs, Some(surviving), table);
    let mut triggers: Vec<Vec<usize>> = vec![Vec::new(); n_syms];
    let tol = (tol_tenths as u64).max(10);
    for (gid, grp) in groups.iter().enumerate() {
        if group_levels[gid] != DISCONNECTED_DIST {
            continue;
        }
        if grp.syms.is_empty() {
            // Pure variable-equality / Skolem-only axiom (e.g. `X = Y`): always relevant at level 1.
            group_levels[gid] = 1;
            continue;
        }
        // Exclude hand-Skolemized opaque witness functions from lowering `min_occ` when the
        // formula group contains at least one non-witness symbol (matching Skolem exclusion).
        let min_occ = grp
            .syms
            .iter()
            .filter(|s| !opaque_witness.get(s.0 as usize).copied().unwrap_or(false))
            .filter_map(|s| occ.get(s.0 as usize).copied())
            .filter(|&c| c > 0)
            .min()
            .or_else(|| {
                grp.syms
                    .iter()
                    .filter_map(|s| occ.get(s.0 as usize).copied())
                    .filter(|&c| c > 0)
                    .min()
            })
            .unwrap_or(1);
        for &s in &grp.syms {
            let c = occ.get(s.0 as usize).copied().unwrap_or(0);
            // Definition-aware SInE: if this axiom defines `s(X_1..X_k)` (e.g. an equational
            // definition or a relational/membership characterization whose definiens mentions
            // rarer auxiliary/destructor symbols), allow `s` itself to trigger its definition
            // whenever `s` is not overly general (`occ[s] <= 32`) and not an opaque witness.
            let is_def_head = c > 0
                && c <= 32
                && !opaque_witness.get(s.0 as usize).copied().unwrap_or(false)
                && grp.defined_heads.contains(&s);
            let triggers_sym = if vampire_sine {
                c > 0 && (c <= sgt || (c as u64) * 10 <= (min_occ as u64) * tol || is_def_head)
            } else {
                c > 0
                    && (((c as u64) * 10 <= (min_occ as u64) * tol && (c == min_occ || c <= sgt))
                        || is_def_head)
            };
            if triggers_sym {
                triggers[s.0 as usize].push(gid);
            }
        }
    }

    let mut frontier: Vec<SymId> = active_syms
        .iter()
        .enumerate()
        .filter_map(|(i, &a)| a.then_some(SymId(i as u32)))
        .collect();
    let depth_limit = max_depth.max(4);
    for d in 1..=depth_limit {
        let mut next_frontier: Vec<SymId> = Vec::new();
        for s in frontier {
            for &gid in &triggers[s.0 as usize] {
                if group_levels[gid] == DISCONNECTED_DIST {
                    group_levels[gid] = d;
                    for &ns in &groups[gid].syms {
                        if let Some(a) = active_syms.get_mut(ns.0 as usize) {
                            if !*a {
                                *a = true;
                                next_frontier.push(ns);
                            }
                        }
                    }
                }
            }
        }
        if d == 1 {
            for ns in depth1_ext_syms.drain(..) {
                if let Some(a) = active_syms.get_mut(ns.0 as usize) {
                    if !*a {
                        *a = true;
                        next_frontier.push(ns);
                    }
                }
            }
        }
        if next_frontier.is_empty() {
            break;
        }
        frontier = next_frontier;
    }

    for (gid, grp) in groups.iter().enumerate() {
        let lvl = group_levels[gid];
        for &pos in &grp.members {
            levels[pos] = lvl;
        }
    }
    levels
}

fn term_is_ground_skolem_free<G: Clone + Ord>(term: &FoTerm, table: &SymTable<G>) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(sym, args) => {
            !table.is_skolem(*sym)
                && !table.is_alias(*sym)
                && args.iter().all(|a| term_is_ground_skolem_free(a, table))
        }
    }
}

/// Twee Goal Transformation (`tgt`): introduce up to 4 fresh constant aliases `u = d` for
/// heavy ground Skolem-free compound terms appearing in conjecture clauses. Because `Alias`
/// symbols have KBO weight 1 and minimal precedence, `u = d` orients `u -> d` and guides
/// equational rewriting toward the goal (`prove_refl` = 1 kernel node!).
pub(in crate::engines::superposition) fn build_twee_alias_clauses<G: Clone + Ord>(
    inputs: &[RawInputClause],
    surviving: &[usize],
    table: &mut SymTable<G>,
) -> Vec<RawInputClause> {
    let mut existing_unit_lhs: HashSet<FoTerm> = HashSet::new();
    for &idx in surviving {
        let inp = &inputs[idx];
        if inp.lits.len() == 1 && inp.lits[0].positive {
            if let FoAtom::Eq(l, r) = &inp.lits[0].atom {
                existing_unit_lhs.insert(l.clone());
                existing_unit_lhs.insert(r.clone());
            }
        }
    }
    let mut cands: Vec<(usize, FoTerm)> = Vec::new();
    let mut seen_terms: HashSet<FoTerm> = HashSet::new();
    let mut visit = |root: &FoTerm, table: &SymTable<G>| {
        let mut stack = vec![root];
        while let Some(t) = stack.pop() {
            if let FoTerm::App(_, args) = t {
                let w = t.weight();
                if !args.is_empty()
                    && (4..=24).contains(&w)
                    && table.term_sort(t) != super::super::term::SORT_PROP
                    && term_is_ground_skolem_free(t, table)
                    && !existing_unit_lhs.contains(t)
                    && seen_terms.insert(t.clone())
                {
                    cands.push((w, t.clone()));
                } else {
                    for a in args {
                        stack.push(a);
                    }
                }
            }
        }
    };
    for &idx in surviving {
        let inp = &inputs[idx];
        if !inp.meta.is_conjecture {
            continue;
        }
        for lit in &inp.lits {
            match &lit.atom {
                FoAtom::Pred(_, args) => {
                    for a in args {
                        visit(a, table);
                    }
                }
                FoAtom::Eq(l, r) => {
                    visit(l, table);
                    visit(r, table);
                }
            }
        }
    }
    cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut out = Vec::new();
    for (_, u) in cands.into_iter().take(4) {
        let d = table.intern_alias(u.clone());
        out.push(RawInputClause {
            lits: vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(u, FoTerm::constant(d)),
            }],
            meta: InputClauseMeta {
                source: InputSource::AliasDef,
                root_source: InputSource::AliasDef,
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: true,
            },
        });
    }
    out
}

/// The clause and its relevance level travel together throughout filtering.
/// The two filter flags also determine whether a saturated pass was complete.
pub(super) struct PassInputs {
    pub(super) active_inputs: Vec<RawInputClause>,
    pub(super) input_sine_levels: Vec<u8>,
    pub(super) filtered_unused: bool,
    pub(super) filtered_by_sine: bool,
}

pub(super) fn prepare(
    inputs: &[RawInputClause],
    base_surviving: &[usize],
    twee_aliases: &[RawInputClause],
    strategy: &StrategySpec,
    table: &SymMeta,
) -> PassInputs {
    let surviving: Vec<usize> = base_surviving.to_vec();
    let (surviving, filtered_unused) = if strategy.prune_unused_funcs {
        prune_unused_func_clauses(inputs, surviving, table)
    } else {
        (surviving, false)
    };

    // Formula-level SInE relevance levels (for both optional hard filtering and `s2a` weighting!).
    // On wide-premise unfiltered passes (`surviving.len() >= 96 && sine_depth == 0`), use tight
    // Vampire SInE parameters (`depth=5, tol=1.2`) so `deriv_dist` captures granular hop distances
    // `0..=5` instead of collapsing all background axioms into hop 1!
    let wide_s2a = surviving.len() >= 96
        && strategy.sine_depth == 0
        && (!strategy.soft_sine || strategy.nongoal_weight_tenths > 10);
    let raw_sine_levels = compute_sine_levels(
        inputs,
        &surviving,
        table,
        if wide_s2a {
            5
        } else {
            strategy.sine_depth.max(4)
        },
        if wide_s2a {
            12
        } else if strategy.sine_tol_tenths > 0 {
            strategy.sine_tol_tenths
        } else {
            20
        },
        strategy.sine_gen_threshold,
        wide_s2a || strategy.vampire_sine,
    );
    let mut filtered_by_sine = false;
    let mut active_inputs: Vec<RawInputClause> = Vec::with_capacity(surviving.len());
    let mut input_sine_levels: Vec<u8> = Vec::with_capacity(surviving.len());
    let sine_min_cl = if strategy.sine_min_clauses > 0 {
        strategy.sine_min_clauses
    } else {
        32
    };
    if strategy.sine_depth > 0 && surviving.len() >= sine_min_cl {
        let kept_non_conj = surviving
            .iter()
            .enumerate()
            .filter(|&(pos, &idx)| {
                let meta = &inputs[idx].meta;
                !meta.is_conjecture
                    && !matches!(meta.root_source, InputSource::FoolAxiom(_))
                    && raw_sine_levels[pos] <= strategy.sine_depth
            })
            .count();
        let min_keep = if strategy.sine_gen_threshold > 0 {
            2
        } else {
            1
        };
        if kept_non_conj >= min_keep {
            for (pos, &idx) in surviving.iter().enumerate() {
                let lvl = raw_sine_levels[pos];
                let is_fool = matches!(inputs[idx].meta.root_source, InputSource::FoolAxiom(_));
                if inputs[idx].meta.is_conjecture || is_fool || lvl <= strategy.sine_depth {
                    active_inputs.push(inputs[idx].clone());
                    input_sine_levels.push(if is_fool { 0 } else { lvl });
                } else {
                    filtered_by_sine = true;
                }
            }
        }
    }
    if active_inputs.is_empty() {
        for (pos, &idx) in surviving.iter().enumerate() {
            active_inputs.push(inputs[idx].clone());
            input_sine_levels.push(raw_sine_levels[pos]);
        }
    }

    if strategy.use_tgt {
        for a in twee_aliases {
            active_inputs.push(a.clone());
            input_sine_levels.push(0);
        }
    }

    PassInputs {
        active_inputs,
        input_sine_levels,
        filtered_unused,
        filtered_by_sine,
    }
}

pub(super) fn clause_limits(active_inputs: &[RawInputClause], tier2: bool) -> (usize, usize) {
    // Adaptive clause size caps: Tier-1 stays strictly bounded at `(12 lits, 144 weight)`;
    // Tier-2 widens dynamically to accommodate wide Horn/algebra/HOL-encoded resolvents
    // (`<= 48 lits, <= 2048 weight`).
    if tier2 {
        let max_inp_lits = active_inputs
            .iter()
            .map(|c| c.lits.len())
            .max()
            .unwrap_or(0);
        let max_inp_w = active_inputs
            .iter()
            .map(|c| (c.lits.iter().map(FoLit::weight).sum::<usize>() + c.lits.len()).min(1536))
            .max()
            .unwrap_or(0);
        (
            max_inp_w
                .saturating_mul(2)
                .max(max_inp_w.saturating_add(64))
                .clamp(160, 2048),
            max_inp_lits
                .saturating_add(6)
                .clamp(MAX_RETAINED_LITERAL_COUNT, 48),
        )
    } else {
        let max_inp_w = active_inputs
            .iter()
            .filter(|c| c.lits.len() <= 14)
            .map(|c| c.lits.iter().map(FoLit::weight).sum::<usize>() + c.lits.len())
            .filter(|&w| w <= 144)
            .max()
            .unwrap_or(0);
        (
            max_inp_w.saturating_add(16).clamp(MAX_CLAUSE_WEIGHT, 144),
            MAX_RETAINED_LITERAL_COUNT,
        )
    }
}

pub(super) fn use_set_of_support(
    active_inputs: &[RawInputClause],
    strategy: &StrategySpec,
    tier2: bool,
) -> bool {
    // Determine whether Set-of-Support (`sos`) is applicable (requires conjecture clauses
    // plus either >= 12 background clauses in Tier-1 [>= 6 in Tier-2/3] or >= 2 pure
    // unit-equality background axioms).
    let non_conj_count = active_inputs
        .iter()
        .filter(|c| !c.meta.is_conjecture)
        .count();
    let conj_count = active_inputs.len() - non_conj_count;
    let all_non_conj_unit_eq = non_conj_count >= 2
        && active_inputs
            .iter()
            .filter(|c| !c.meta.is_conjecture)
            .all(|c| {
                c.lits.len() == 1
                    && c.lits[0].positive
                    && matches!(c.lits[0].atom, FoAtom::Eq(_, _))
            });
    let min_bg = if tier2 { 6 } else { 12 };
    strategy.sos && conj_count > 0 && (non_conj_count >= min_bg || all_non_conj_unit_eq)
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::CanonicalTerm;

    fn mk_raw(lits: Vec<FoLit>, src: InputSource, is_conjecture: bool) -> RawInputClause {
        RawInputClause {
            lits,
            meta: InputClauseMeta {
                source: src,
                root_source: src,
                step: Arc::new(CnfStep::Leaf),
                is_conjecture,
            },
        }
    }

    #[test]
    fn unit_subsumption_and_nested_zero_ary_orphan_pruning_behave_precisely() {
        let mut sym_tab = SymTable::<u32>::new();
        let s_app = sym_tab.intern(CanonicalTerm::Global(1), 2);
        let c2_img = sym_tab.intern(CanonicalTerm::Global(2), 1);
        let c0_img = sym_tab.intern(CanonicalTerm::Global(3), 0); // 1-source nested orphan
        let c2_a = sym_tab.intern(CanonicalTerm::Global(4), 1);
        let c2_b = sym_tab.intern(CanonicalTerm::Global(5), 1);
        let c0_bridge = sym_tab.intern(CanonicalTerm::Global(6), 0); // 2-source bridge!
        let c0_const = sym_tab.intern(CanonicalTerm::Global(7), 0); // bare RHS f(x) = c0
        let c2_const = sym_tab.intern(CanonicalTerm::Global(8), 1);
        let c0_erase = sym_tab.intern(CanonicalTerm::Global(9), 0); // variable-erasing
        let c2_erase = sym_tab.intern(CanonicalTerm::Global(10), 2);
        let p_goal = sym_tab.intern(CanonicalTerm::Global(11), 1);
        let c0_in = sym_tab.intern(CanonicalTerm::Global(12), 0); // 2 clauses, 1 subsumed by other!
        let c2_in = sym_tab.intern(CanonicalTerm::Global(13), 2);
        let c_bool = sym_tab.intern(CanonicalTerm::Global(14), 0);
        let meta = sym_tab.snapshot_meta();

        let v = |i: u32| FoTerm::Var(VarId::new(i, 0));
        let app = |s: SymId, args: Vec<FoTerm>| FoTerm::app(s, args);
        let eq = |l: FoTerm, r: FoTerm| {
            vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(l, r),
            }]
        };

        let inputs = vec![
            // 0: explicit conjecture mentioning `c2_img`, `c2_const`, `c2_erase`
            mk_raw(
                vec![
                    FoLit {
                        positive: false,
                        atom: FoAtom::pred(p_goal, [app(c2_img, vec![v(0)])]),
                    },
                    FoLit {
                        positive: false,
                        atom: FoAtom::pred(p_goal, [app(c2_const, vec![v(0)])]),
                    },
                    FoLit {
                        positive: false,
                        atom: FoAtom::pred(p_goal, [app(c2_erase, vec![v(0), v(1)])]),
                    },
                ],
                InputSource::Hyp(0),
                true,
            ),
            // 1: 1-source nested orphan `c2_img(X) = s_app(c0_img, X)` -> MUST DROP
            mk_raw(
                eq(app(c2_img, vec![v(0)]), app(s_app, vec![app(c0_img, vec![]), v(0)])),
                InputSource::Premise(1),
                false,
            ),
            // 2 & 3: 2-source bridging constant `c0_bridge` -> MUST KEEP BOTH
            mk_raw(
                eq(app(c2_a, vec![v(0)]), app(s_app, vec![app(c0_bridge, vec![]), v(0)])),
                InputSource::Premise(2),
                false,
            ),
            mk_raw(
                eq(app(c2_b, vec![v(0)]), app(s_app, vec![app(c0_bridge, vec![]), v(0)])),
                InputSource::Premise(3),
                false,
            ),
            // 4: bare constant function `c2_const(X) = c0_const` -> MUST KEEP
            mk_raw(
                eq(app(c2_const, vec![v(0)]), app(c0_const, vec![])),
                InputSource::Premise(4),
                false,
            ),
            // 5: variable-erasing `c2_erase(X, Y) = s_app(c0_erase, X)` -> MUST KEEP
            mk_raw(
                eq(
                    app(c2_erase, vec![v(0), v(1)]),
                    app(s_app, vec![app(c0_erase, vec![]), v(0)]),
                ),
                InputSource::Premise(5),
                false,
            ),
            // 6 & 7: general + specialized `c0_in` (`c2_in(T, X) = s_app(s_app(c0_in, T), X)` and `T := bool`)
            mk_raw(
                eq(
                    app(c2_in, vec![v(0), v(1)]),
                    app(s_app, vec![app(s_app, vec![app(c0_in, vec![]), v(0)]), v(1)]),
                ),
                InputSource::Premise(6),
                false,
            ),
            mk_raw(
                eq(
                    app(c2_in, vec![app(c_bool, vec![]), v(1)]),
                    app(
                        s_app,
                        vec![
                            app(s_app, vec![app(c0_in, vec![]), app(c_bool, vec![])]),
                            v(1),
                        ],
                    ),
                ),
                InputSource::Premise(7),
                false,
            ),
        ];

        let all: Vec<usize> = (0..inputs.len()).collect();
        let (after_sub, _) = prune_subsumed_input_units(&inputs, all, &[]);
        assert!(
            !after_sub.contains(&7) && after_sub.contains(&6),
            "specialized instance 7 must be subsumed by general unit 6: {after_sub:?}"
        );
        let (after_orphan, pruned) = prune_unused_func_clauses(&inputs, after_sub, &meta);
        assert!(pruned);
        assert!(!after_orphan.contains(&1), "1-source nested orphan 1 must be dropped");
        assert!(!after_orphan.contains(&6), "deduped 1-source c0_in 6 must be dropped");
        assert!(after_orphan.contains(&0), "conjecture must be kept");
        assert!(after_orphan.contains(&2) && after_orphan.contains(&3), "2-source bridge must be kept");
        assert!(after_orphan.contains(&4), "bare constant RHS f(x)=c0 must be kept");
        assert!(after_orphan.contains(&5), "variable-erasing equation must be kept");

        // multi-clause InputSource sharing `c0_conj` AND 0-ary base `a = s_app(c0_w, a)` must be kept!
        let c0_conj = sym_tab.intern(CanonicalTerm::Global(15), 0);
        let c0_witness = sym_tab.intern(CanonicalTerm::Global(16), 0);
        let c_a = sym_tab.intern(CanonicalTerm::Global(17), 0);
        let meta2 = sym_tab.snapshot_meta();
        let inputs2 = vec![
            mk_raw(
                vec![FoLit {
                    positive: false,
                    atom: FoAtom::pred(p_goal, [app(c2_img, vec![app(c_a, vec![])])]),
                }],
                InputSource::Hyp(0),
                true,
            ),
            // Two clauses from the SAME Premise(10) sharing `c0_conj` -> MUST KEEP BOTH
            mk_raw(
                eq(
                    app(c2_img, vec![v(0)]),
                    app(s_app, vec![app(c0_conj, vec![]), v(0)]),
                ),
                InputSource::Premise(10),
                false,
            ),
            mk_raw(
                vec![FoLit {
                    positive: true,
                    atom: FoAtom::pred(p_goal, [app(c0_conj, vec![])]),
                }],
                InputSource::Premise(10),
                false,
            ),
            // 0-ary base witness `c_a = s_app(c0_witness, c_a)` -> MUST KEEP
            mk_raw(
                eq(
                    app(c_a, vec![]),
                    app(s_app, vec![app(c0_witness, vec![]), app(c_a, vec![])]),
                ),
                InputSource::Premise(11),
                false,
            ),
        ];
        let (surv2, pruned2) =
            prune_unused_func_clauses(&inputs2, (0..inputs2.len()).collect(), &meta2);
        assert!(!pruned2 && surv2.len() == inputs2.len());
    }

    #[test]
    fn wide_premise_unfiltered_sine_levels_preserve_granular_hops() {
        use super::super::super::ordering::{LitSelection, OrderingKind};

        let mut sym_tab = SymTable::<u32>::new();
        let hub = sym_tab.intern(CanonicalTerm::Global(1), 1);
        let p_syms: Vec<SymId> = (2..=120u32)
            .map(|id| sym_tab.intern(CanonicalTerm::Global(id), 1))
            .collect();
        let c0 = sym_tab.intern(CanonicalTerm::Global(500), 0);
        let meta = sym_tab.snapshot_meta();
        let x = FoTerm::Var(VarId(0));
        let a = FoTerm::constant(c0);

        let mut inputs = Vec::new();
        // 0: Conjecture mentions `p_syms[0]` and frequent `hub`
        inputs.push(mk_raw(
            vec![
                FoLit { positive: false, atom: FoAtom::pred(p_syms[0], [a.clone()]) },
                FoLit { positive: false, atom: FoAtom::pred(hub, [a]) },
            ],
            InputSource::Hyp(0),
            true,
        ));
        // 1..=3: Chain `p_0 -> p_1 -> p_2 -> p_3` (hops 1, 2, 3), all also sharing frequent `hub`!
        for hop in 0..3usize {
            inputs.push(mk_raw(
                vec![
                    FoLit { positive: false, atom: FoAtom::pred(p_syms[hop], [x.clone()]) },
                    FoLit { positive: true, atom: FoAtom::pred(p_syms[hop + 1], [x.clone()]) },
                    FoLit { positive: false, atom: FoAtom::pred(hub, [x.clone()]) },
                ],
                InputSource::Premise(hop),
                false,
            ));
        }
        // 4..104: 100 unrelated background axioms sharing `hub` with distinct predicates `p_10..p_109`
        for k in 0..100usize {
            inputs.push(mk_raw(
                vec![
                    FoLit { positive: false, atom: FoAtom::pred(hub, [x.clone()]) },
                    FoLit { positive: true, atom: FoAtom::pred(p_syms[10 + k], [x.clone()]) },
                ],
                InputSource::Premise(10 + k),
                false,
            ));
        }
        let surv: Vec<usize> = (0..inputs.len()).collect();
        let strat = StrategySpec::tier1(
            OrderingKind::Kbo,
            LitSelection::Lookahead,
            true,
            false,
            false,
            0, // unfiltered (`sine_depth == 0`)
            20,
            false,
            false,
        );
        let prep = prepare(&inputs, &surv, &[], &strat, &meta);
        assert_eq!(prep.input_sine_levels[0], 0, "conjecture must have dist 0");
        assert_eq!(prep.input_sine_levels[1], 1, "hop-1 axiom must have dist 1");
        assert_eq!(prep.input_sine_levels[2], 2, "hop-2 axiom must have dist 2");
        assert_eq!(prep.input_sine_levels[3], 3, "hop-3 axiom must have dist 3");
        assert!(
            prep.input_sine_levels[10] >= 5,
            "unrelated hub-only axioms must stay far/disconnected (got {})",
            prep.input_sine_levels[10]
        );
    }
}
