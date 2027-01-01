//! Symbol precedence construction and definitional weight adjustment.

use std::cmp::Reverse;

use super::super::cnf::{InputSource, RawInputClause};
use super::super::term::{FoAtom, FoTerm, SymId, SymMeta, VarId};
use super::{SymPrecedence, SymPrecedenceKind};

fn build_ho_structural(table: &SymMeta) -> Vec<bool> {
    let n = table.len();
    let has_any = (0..n).any(|i| {
        let s = SymId(i as u32);
        table.is_structural(s) && table.arity(s) >= 1
    });
    if !has_any {
        return Vec::new();
    }
    (0..n)
        .map(|i| {
            let s = SymId(i as u32);
            table.is_structural(s) && table.arity(s) >= 1
        })
        .collect()
}

impl SymPrecedence {
    /// Definitional precedence + predicate-boosted KBO weights:
    /// - Original symbols strictly outrank Skolem symbols (`!is_skolem`), so Skolem witnesses
    ///   never suppress unfolding of defined predicates (`subset`, `trans`, etc.) under LPO/KBO.
    /// - Predicates outrank functions, and rarer predicates outrank frequent ones (`in`).
    /// - Rarer non-Skolem predicates receive KBO weight 5 (all weights >= 1 => 100% admissible).
    fn by_def_weighted(
        table: &SymMeta,
        freqs: &[u32],
        is_pred: &[bool],
        demote_tseitin: bool,
    ) -> Self {
        let n = table.len();
        let mut syms: Vec<SymId> = (0..n as u32).map(SymId).collect();
        syms.sort_by_key(|&s| {
            let idx = s.0 as usize;
            let f = freqs.get(idx).copied().unwrap_or(0);
            let p = is_pred.get(idx).copied().unwrap_or(false);
            let not_ts = !table.is_split_pred(s) && (!demote_tseitin || !table.is_tseitin(s));
            (
                !table.is_fool_const(s),
                !table.is_split_pred(s),
                !table.is_alias(s),
                !table.is_skolem(s),
                not_ts,
                p,
                Reverse(f),
                table.arity(s),
                s.0,
            )
        });
        let mut ranks = vec![0u32; n];
        for (rank, sym) in syms.into_iter().enumerate() {
            ranks[sym.0 as usize] = rank as u32;
        }
        let max_pred_freq = (0..n)
            .filter(|&i| is_pred.get(i).copied().unwrap_or(false))
            .map(|i| freqs.get(i).copied().unwrap_or(0))
            .max()
            .unwrap_or(0);
        let mut weights = vec![1usize; n];
        for (i, w) in weights.iter_mut().enumerate() {
            let sym = SymId(i as u32);
            let p = is_pred.get(i).copied().unwrap_or(false);
            let f = freqs.get(i).copied().unwrap_or(0);
            if p && !table.is_skolem(sym)
                && !table.is_structural(sym)
                && !table.is_split_pred(sym)
                && (!demote_tseitin || !table.is_tseitin(sym))
                && f < max_pred_freq
            {
                *w = 5;
            }
        }
        let uniform_weights = weights.iter().all(|&w| w == 1);
        let split_preds = (0..n).map(|i| table.is_split_pred(SymId(i as u32))).collect();
        let ho_structural = build_ho_structural(table);
        let fool_const_count = (0..n)
            .filter(|&i| table.is_fool_const(SymId(i as u32)))
            .count() as u32;
        Self {
            ranks,
            weights,
            uniform_weights,
            split_preds,
            ho_structural,
            fool_const_count,
        }
    }

    /// Arity-weighted precedence & KBO weights (inspired by Vampire `kws=arity`).
    fn by_arity_weighted(table: &SymMeta, is_pred: &[bool]) -> Self {
        let n = table.len();
        let mut syms: Vec<SymId> = (0..n as u32).map(SymId).collect();
        syms.sort_by_key(|&s| {
            let p = is_pred.get(s.0 as usize).copied().unwrap_or(false);
            (
                !table.is_fool_const(s),
                !table.is_split_pred(s),
                !table.is_alias(s),
                !table.is_skolem(s),
                table.arity(s),
                p,
                s.0,
            )
        });
        let mut ranks = vec![0u32; n];
        for (rank, sym) in syms.into_iter().enumerate() {
            ranks[sym.0 as usize] = rank as u32;
        }
        let mut weights = vec![1usize; n];
        for (i, w) in weights.iter_mut().enumerate() {
            let sym = SymId(i as u32);
            *w = if table.is_skolem(sym) || table.is_split_pred(sym) {
                1
            } else {
                table.arity(sym).max(1)
            };
        }
        let uniform_weights = weights.iter().all(|&w| w == 1);
        let split_preds = (0..n).map(|i| table.is_split_pred(SymId(i as u32))).collect();
        let ho_structural = build_ho_structural(table);
        let fool_const_count = (0..n)
            .filter(|&i| table.is_fool_const(SymId(i as u32)))
            .count() as u32;
        Self {
            ranks,
            weights,
            uniform_weights,
            split_preds,
            ho_structural,
            fool_const_count,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::engines::superposition) fn by_kind(
        kind: SymPrecedenceKind,
        table: &SymMeta,
        freqs: &[u32],
        is_pred: &[bool],
        inputs: &[RawInputClause],
        is_tier2: bool,
        demote_tseitin: bool,
        cap_ground_defs: bool,
    ) -> Self {
        match kind {
            SymPrecedenceKind::DefWeighted => {
                let mut p = Self::by_def_weighted(table, freqs, is_pred, demote_tseitin);
                p.apply_distributivity_precedence(inputs, table);
                p.apply_definitional_weights(inputs, table, is_tier2, cap_ground_defs);
                p.uniform_weights = p.weights.iter().all(|&w| w == 1);
                p
            }
            SymPrecedenceKind::Arity => {
                let mut p = Self::by_arity_weighted(table, is_pred);
                p.apply_distributivity_precedence(inputs, table);
                p
            }
            SymPrecedenceKind::InvFreq => {
                let n = table.len();
                let mut syms: Vec<SymId> = (0..n as u32).map(SymId).collect();
                syms.sort_by_key(|&s| {
                    let idx = s.0 as usize;
                    let f = freqs.get(idx).copied().unwrap_or(0);
                    let p = is_pred.get(idx).copied().unwrap_or(false);
                    (
                        !table.is_fool_const(s),
                        !table.is_split_pred(s),
                        !table.is_alias(s),
                        !table.is_skolem(s),
                        p,
                        Reverse(f),
                        table.arity(s),
                        s.0,
                    )
                });
                let mut ranks = vec![0u32; n];
                for (rank, sym) in syms.into_iter().enumerate() {
                    ranks[sym.0 as usize] = rank as u32;
                }
                let split_preds = (0..n).map(|i| table.is_split_pred(SymId(i as u32))).collect();
                let ho_structural = build_ho_structural(table);
                let fool_const_count = (0..n)
                    .filter(|&i| table.is_fool_const(SymId(i as u32)))
                    .count() as u32;
                Self {
                    ranks,
                    weights: vec![1usize; n],
                    uniform_weights: true,
                    split_preds,
                    ho_structural,
                    fool_const_count,
                }
            }
            SymPrecedenceKind::Frequency => {
                let n = table.len();
                let mut syms: Vec<SymId> = (0..n as u32).map(SymId).collect();
                syms.sort_by_key(|&s| {
                    let idx = s.0 as usize;
                    let f = freqs.get(idx).copied().unwrap_or(0);
                    let p = is_pred.get(idx).copied().unwrap_or(false);
                    (
                        !table.is_fool_const(s),
                        !table.is_split_pred(s),
                        !table.is_alias(s),
                        !table.is_skolem(s),
                        p,
                        f,
                        table.arity(s),
                        s.0,
                    )
                });
                let mut ranks = vec![0u32; n];
                for (rank, sym) in syms.into_iter().enumerate() {
                    ranks[sym.0 as usize] = rank as u32;
                }
                let split_preds = (0..n).map(|i| table.is_split_pred(SymId(i as u32))).collect();
                let ho_structural = build_ho_structural(table);
                let fool_const_count = (0..n)
                    .filter(|&i| table.is_fool_const(SymId(i as u32)))
                    .count() as u32;
                Self {
                    ranks,
                    weights: vec![1usize; n],
                    uniform_weights: true,
                    split_preds,
                    ho_structural,
                    fool_const_count,
                }
            }
            SymPrecedenceKind::InvArity => {
                let n = table.len();
                let mut syms: Vec<SymId> = (0..n as u32).map(SymId).collect();
                syms.sort_by_key(|&s| {
                    let idx = s.0 as usize;
                    let p = is_pred.get(idx).copied().unwrap_or(false);
                    (
                        !table.is_fool_const(s),
                        !table.is_split_pred(s),
                        !table.is_alias(s),
                        !table.is_skolem(s),
                        p,
                        Reverse(table.arity(s)),
                        s.0,
                    )
                });
                let mut ranks = vec![0u32; n];
                for (rank, sym) in syms.into_iter().enumerate() {
                    ranks[sym.0 as usize] = rank as u32;
                }
                let split_preds = (0..n).map(|i| table.is_split_pred(SymId(i as u32))).collect();
                let ho_structural = build_ho_structural(table);
                let fool_const_count = (0..n)
                    .filter(|&i| table.is_fool_const(SymId(i as u32)))
                    .count() as u32;
                Self {
                    ranks,
                    weights: vec![1usize; n],
                    uniform_weights: true,
                    split_preds,
                    ho_structural,
                    fool_const_count,
                }
            }
            SymPrecedenceKind::ConstMax => {
                let n = table.len();
                let mut syms: Vec<SymId> = (0..n as u32).map(SymId).collect();
                syms.sort_by_key(|&s| {
                    let idx = s.0 as usize;
                    let p = is_pred.get(idx).copied().unwrap_or(false);
                    let is_const = !p && !table.is_fool_const(s) && table.arity(s) == 0;
                    (
                        !table.is_fool_const(s),
                        !table.is_split_pred(s),
                        !table.is_alias(s),
                        !table.is_skolem(s),
                        is_const,
                        p,
                        table.arity(s),
                        s.0,
                    )
                });
                let mut ranks = vec![0u32; n];
                for (rank, sym) in syms.into_iter().enumerate() {
                    ranks[sym.0 as usize] = rank as u32;
                }
                let mut weights = vec![1usize; n];
                for (i, w) in weights.iter_mut().enumerate() {
                    let sym = SymId(i as u32);
                    let p = is_pred.get(i).copied().unwrap_or(false);
                    if !p
                        && !table.is_fool_const(sym)
                        && !table.is_alias(sym)
                        && !table.is_skolem(sym)
                        && table.arity(sym) == 0
                    {
                        *w = 3;
                    }
                }
                let uniform_weights = weights.iter().all(|&w| w == 1);
                let split_preds = (0..n).map(|i| table.is_split_pred(SymId(i as u32))).collect();
                let ho_structural = build_ho_structural(table);
                let fool_const_count = (0..n)
                    .filter(|&i| table.is_fool_const(SymId(i as u32)))
                    .count() as u32;
                Self {
                    ranks,
                    weights,
                    uniform_weights,
                    split_preds,
                    ho_structural,
                    fool_const_count,
                }
            }
            SymPrecedenceKind::Occurrence => {
                // Vampire `sp=occurrence`: symbols occurring later in the axiom dependency chain
                // (and conjecture-only symbols) strictly outrank earlier primitive symbols so
                // derived definitions naturally orient left-to-right into primitives.
                let n = table.len();
                let mut first_occ = vec![usize::MAX; n];
                let mut seq = 0usize;
                fn mark_term(t: &FoTerm, first_occ: &mut [usize], seq: &mut usize) {
                    if let FoTerm::App(sym, args) = t {
                        let i = sym.0 as usize;
                        if let Some(slot) = first_occ.get_mut(i) {
                            if *slot == usize::MAX {
                                *slot = *seq;
                                *seq += 1;
                            }
                        }
                        for a in args {
                            mark_term(a, first_occ, seq);
                        }
                    }
                }
                for want_conj in [false, true] {
                    for inp in inputs {
                        if inp.meta.is_conjecture != want_conj {
                            continue;
                        }
                        for lit in &inp.lits {
                            match &lit.atom {
                                FoAtom::Pred(p, args) => {
                                    let i = p.0 as usize;
                                    if let Some(slot) = first_occ.get_mut(i) {
                                        if *slot == usize::MAX {
                                            *slot = seq;
                                            seq += 1;
                                        }
                                    }
                                    for a in args {
                                        mark_term(a, &mut first_occ, &mut seq);
                                    }
                                }
                                FoAtom::Eq(l, r) => {
                                    mark_term(l, &mut first_occ, &mut seq);
                                    mark_term(r, &mut first_occ, &mut seq);
                                }
                            }
                        }
                    }
                }
                let mut syms: Vec<SymId> = (0..n as u32).map(SymId).collect();
                syms.sort_by_key(|&s| {
                    let idx = s.0 as usize;
                    let p = is_pred.get(idx).copied().unwrap_or(false);
                    (
                        !table.is_fool_const(s),
                        !table.is_split_pred(s),
                        !table.is_alias(s),
                        !table.is_skolem(s),
                        p,
                        first_occ[idx],
                        s.0,
                    )
                });
                let mut ranks = vec![0u32; n];
                for (rank, sym) in syms.into_iter().enumerate() {
                    ranks[sym.0 as usize] = rank as u32;
                }
                let split_preds = (0..n).map(|i| table.is_split_pred(SymId(i as u32))).collect();
                let ho_structural = build_ho_structural(table);
                let fool_const_count = (0..n)
                    .filter(|&i| table.is_fool_const(SymId(i as u32)))
                    .count() as u32;
                Self {
                    ranks,
                    weights: vec![1usize; n],
                    uniform_weights: true,
                    split_preds,
                    ho_structural,
                    fool_const_count,
                }
            }
            SymPrecedenceKind::UnaryFirst => {
                // Vampire `sp=unary_first`: unary non-Skolem symbols maximal (so unary inverses,
                // negations, and sort projections orient cleanly), ties by `Reverse(freq)`,
                // `arity`, `s.0`.
                let n = table.len();
                let mut syms: Vec<SymId> = (0..n as u32).map(SymId).collect();
                syms.sort_by_key(|&s| {
                    let idx = s.0 as usize;
                    let f = freqs.get(idx).copied().unwrap_or(0);
                    let p = is_pred.get(idx).copied().unwrap_or(false);
                    let is_unary = !p
                        && !table.is_fool_const(s)
                        && !table.is_split_pred(s)
                        && !table.is_alias(s)
                        && !table.is_skolem(s)
                        && table.arity(s) == 1;
                    (
                        !table.is_fool_const(s),
                        !table.is_split_pred(s),
                        !table.is_alias(s),
                        !table.is_skolem(s),
                        p,
                        is_unary,
                        Reverse(f),
                        table.arity(s),
                        s.0,
                    )
                });
                let mut ranks = vec![0u32; n];
                for (rank, sym) in syms.into_iter().enumerate() {
                    ranks[sym.0 as usize] = rank as u32;
                }
                let split_preds = (0..n).map(|i| table.is_split_pred(SymId(i as u32))).collect();
                let ho_structural = build_ho_structural(table);
                let fool_const_count = (0..n)
                    .filter(|&i| table.is_fool_const(SymId(i as u32)))
                    .count() as u32;
                Self {
                    ranks,
                    weights: vec![1usize; n],
                    uniform_weights: true,
                    split_preds,
                    ho_structural,
                    fool_const_count,
                }
            }
        }
    }
    /// `f(x_1..x_k) = R(x_1..x_k)` (where `f ∉ R`, `R` is compound, and `R.weight() <= 24`,
    /// e.g. `union(X0, X1) = unions(pairset(X0, X1))` and `c4 = union(c0, B)`).
    ///
    /// Every symbol weight remains in `1..=64` with `w_var = 1`, preserving 100% KBO
    /// admissibility while turning definitional equalities into terminating forward demodulation!
    fn apply_definitional_weights(
        &mut self,
        inputs: &[RawInputClause],
        table: &SymMeta,
        is_tier2: bool,
        cap_ground_defs: bool,
    ) {
        fn term_contains_sym(t: &FoTerm, target: SymId) -> bool {
            match t {
                FoTerm::Var(_) => false,
                FoTerm::App(s, args) => {
                    *s == target || args.iter().any(|a| term_contains_sym(a, target))
                }
            }
        }
        fn collect_vars(t: &FoTerm, out: &mut Vec<VarId>) {
            match t {
                FoTerm::Var(v) => {
                    if !out.contains(v) {
                        out.push(*v);
                    }
                }
                FoTerm::App(_, args) => {
                    for a in args {
                        collect_vars(a, out);
                    }
                }
            }
        }
        fn term_kbo_w(t: &FoTerm, weights: &[usize]) -> usize {
            match t {
                FoTerm::Var(_) => 1,
                FoTerm::App(s, args) => {
                    let mut w = weights.get(s.0 as usize).copied().unwrap_or(1);
                    for a in args {
                        w = w.saturating_add(term_kbo_w(a, weights));
                    }
                    w
                }
            }
        }
        fn max_rank_in_term(t: &FoTerm, ranks: &[u32]) -> u32 {
            match t {
                FoTerm::Var(_) => 0,
                FoTerm::App(s, args) => {
                    let mut m = ranks.get(s.0 as usize).copied().unwrap_or(0);
                    for a in args {
                        m = m.max(max_rank_in_term(a, ranks));
                    }
                    m
                }
            }
        }

        let n = self.weights.len();
        let mut def_rhs: Vec<Option<&FoTerm>> = vec![None; n];
        let mut def_ambiguous = vec![false; n];
        let mut wrapped_def_rhs: Vec<Option<&FoTerm>> = vec![None; n];
        let mut wrapped_def_ambiguous = vec![false; n];
        let mut same_size_aliases: Vec<(usize, usize, &FoTerm)> = Vec::new();

        for inp in inputs {
            if inp.lits.len() != 1
                || !inp.lits[0].positive
                || matches!(inp.meta.source, InputSource::AliasDef)
            {
                continue;
            }
            let FoAtom::Eq(l, r) = &inp.lits[0].atom else {
                continue;
            };
            for (lhs, rhs) in [(l, r), (r, l)] {
                let FoTerm::App(f, args) = lhs else {
                    continue;
                };
                let fi = f.0 as usize;
                if fi >= n
                    || table.is_fool_const(*f)
                    || table.is_skolem(*f)
                    || table.is_alias(*f)
                    || *f == table.empty_set_sym
                {
                    continue;
                }
                let FoTerm::App(rf, r_args) = rhs else {
                    continue;
                };
                // Tier-2 binary sort-wrapped definitions (e.g. HOL4/Coq/Isabelle type tags):
                // `w(T, f(arg_1..arg_k)) = w(T, rhs_inner)` where `f ∉ rhs` and `vars(rhs) ⊆ vars(lhs)`.
                // Checked BEFORE the bare `rhs.weight() > 112 || term_contains_sym(rhs, *f)` guard
                // because the outer wrapper `*f == *rf` always appears on both sides!
                if is_tier2 && *rf == *f && args.len() == 2 && r_args.len() == 2 {
                    if args[0] == r_args[0] && rhs.weight() <= 224 && rhs.weight() > lhs.weight() {
                        if let FoTerm::App(def_f, def_args) = &args[1] {
                            let dfi = def_f.0 as usize;
                            let rhs_compound = matches!(&r_args[1], FoTerm::App(ri, ra) if !ra.is_empty() && !table.is_structural(*ri));
                            if dfi < n
                                && *def_f != *f
                                && rhs_compound
                                && !def_args.is_empty()
                                && !table.is_fool_const(*def_f)
                                && !table.is_skolem(*def_f)
                                && !table.is_alias(*def_f)
                                && *def_f != table.empty_set_sym
                                && !term_contains_sym(&args[0], *def_f)
                                && !term_contains_sym(rhs, *def_f)
                            {
                                let mut param_vars = Vec::with_capacity(def_args.len());
                                let mut ok_params = true;
                                for da in def_args {
                                    let pv = match da {
                                        FoTerm::Var(v) => Some(*v),
                                        FoTerm::App(wa, wargs)
                                            if *wa == *f && wargs.len() == 2 =>
                                        {
                                            match &wargs[1] {
                                                FoTerm::Var(v) => Some(*v),
                                                _ => None,
                                            }
                                        }
                                        _ => None,
                                    };
                                    if let Some(v) = pv {
                                        if !param_vars.contains(&v) {
                                            param_vars.push(v);
                                            continue;
                                        }
                                    }
                                    ok_params = false;
                                    break;
                                }
                                if ok_params {
                                    let mut lhs_vars = Vec::new();
                                    let mut rhs_vars = Vec::new();
                                    collect_vars(lhs, &mut lhs_vars);
                                    collect_vars(rhs, &mut rhs_vars);
                                    if rhs_vars.iter().all(|v| lhs_vars.contains(v)) {
                                        if let Some(prev) = wrapped_def_rhs[dfi] {
                                            if prev != rhs {
                                                wrapped_def_ambiguous[dfi] = true;
                                            }
                                        } else {
                                            wrapped_def_rhs[dfi] = Some(rhs);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                if r_args.is_empty()
                    || rhs.weight() > 112
                    || table.is_structural(*rf)
                    || term_contains_sym(rhs, *f)
                {
                    continue;
                }
                // All arguments on LHS must be distinct variables covering all variables in `rhs`.
                let mut lhs_vars = Vec::with_capacity(args.len());
                let mut all_distinct_vars = true;
                for a in args {
                    if let FoTerm::Var(v) = a {
                        if !lhs_vars.contains(v) {
                            lhs_vars.push(*v);
                            continue;
                        }
                    }
                    all_distinct_vars = false;
                    break;
                }
                if all_distinct_vars {
                    let mut rhs_vars = Vec::new();
                    collect_vars(rhs, &mut rhs_vars);
                    if !rhs_vars.iter().all(|v| lhs_vars.contains(v)) {
                        continue;
                    }
                    let lw = lhs.weight();
                    let rw = rhs.weight();
                    if cap_ground_defs && args.is_empty() {
                        continue;
                    }
                    // Only expanding definitions (`rhs.weight() > lhs.weight()`) seed `def_rhs`;
                    // same-size aliases `a(x̄) = b(x̄)` are stratified afterward (`a -> b -> rhs`)
                    // so they NEVER poison `def_ambiguous[b]` or create symmetric weight cycles!
                    if rw <= lw {
                        let rfi = rf.0 as usize;
                        if rw == lw && rfi < n && rfi != fi {
                            same_size_aliases.push((fi, rfi, rhs));
                        }
                        continue;
                    }
                    if let Some(prev) = def_rhs[fi] {
                        if prev != rhs {
                            def_ambiguous[fi] = true;
                        }
                    } else {
                        def_rhs[fi] = Some(rhs);
                    }
                } else if is_tier2 && args.len() == 1 && rhs.weight() <= 24 {
                    // Tier-2 2-level linear definitions `f(g(x_1..x_k)) = RHS(x_1..x_k)`
                    // (e.g. `carrier(prod_top(X0, X1)) = prod_set(X0, ...)`): boost `g`
                    // so `f(g(x̄)) ≻_kbo RHS(x̄)` cleanly without weight cycles!
                    if let FoTerm::App(g, g_args) = &args[0] {
                        let gi = g.0 as usize;
                        if gi < n
                            && !g_args.is_empty()
                            && *g != *f
                            && !table.is_fool_const(*g)
                            && !table.is_skolem(*g)
                            && !table.is_alias(*g)
                            && *g != table.empty_set_sym
                            && !term_contains_sym(rhs, *g)
                            && rhs.weight() > lhs.weight()
                        {
                            let mut g_vars = Vec::with_capacity(g_args.len());
                            let mut g_distinct = true;
                            for ga in g_args {
                                if let FoTerm::Var(v) = ga {
                                    if !g_vars.contains(v) {
                                        g_vars.push(*v);
                                        continue;
                                    }
                                }
                                g_distinct = false;
                                break;
                            }
                            if g_distinct {
                                let mut rhs_vars = Vec::new();
                                collect_vars(rhs, &mut rhs_vars);
                                if rhs_vars.iter().all(|v| g_vars.contains(v)) {
                                    if let Some(prev) = def_rhs[gi] {
                                        if prev != rhs {
                                            def_ambiguous[gi] = true;
                                        }
                                    } else {
                                        def_rhs[gi] = Some(rhs);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Stratified alias cascade: if `a(x̄) = b(x̄)` and `b` has an unambiguous expanding def
        // while `a` does not, orient `a -> b -> big_rhs`.
        for _ in 0..3 {
            let mut propagated = false;
            for &(fi, rfi, rhs) in &same_size_aliases {
                if def_rhs[fi].is_none()
                    && !def_ambiguous[fi]
                    && def_rhs[rfi].is_some()
                    && !def_ambiguous[rfi]
                {
                    def_rhs[fi] = Some(rhs);
                    propagated = true;
                }
            }
            if !propagated {
                break;
            }
        }

        for _ in 0..6 {
            let mut changed = false;
            for fi in 0..n {
                if def_ambiguous[fi] {
                    continue;
                }
                let Some(rhs) = def_rhs[fi] else {
                    continue;
                };
                let rw = term_kbo_w(rhs, &self.weights);
                let needed_w = rw.saturating_add(1);
                if needed_w <= 128 && self.weights[fi] < needed_w {
                    self.weights[fi] = needed_w;
                    changed = true;
                }
                let needed_r = max_rank_in_term(rhs, &self.ranks).saturating_add(1);
                if self.ranks[fi] < needed_r {
                    self.ranks[fi] = needed_r;
                    changed = true;
                }
            }
            for fi in 0..n {
                if wrapped_def_ambiguous[fi] {
                    continue;
                }
                let Some(rhs) = wrapped_def_rhs[fi] else {
                    continue;
                };
                let needed_r = max_rank_in_term(rhs, &self.ranks).saturating_add(1);
                if self.ranks[fi] < needed_r {
                    self.ranks[fi] = needed_r;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        self.canonicalize_ranks();
    }

    /// Distributivity-aware LPO precedence: for axioms `f(g(X, Y), Z) = g(f(X, Z), f(Y, Z))`
    /// or `f(X, g(Y, Z)) = g(f(X, Y), f(X, Z))` with distinct variables `X, Y, Z`, orient `f ≻ g`
    /// so multiplication/composition distributes cleanly over addition/join under LPO (`KLE*`, `REL*`).
    fn apply_distributivity_precedence(&mut self, inputs: &[RawInputClause], table: &SymMeta) {
        let n = self.ranks.len();
        let mut changed = false;
        for inp in inputs {
            if inp.lits.len() != 1
                || !inp.lits[0].positive
                || matches!(inp.meta.source, InputSource::AliasDef)
            {
                continue;
            }
            let FoAtom::Eq(l, r) = &inp.lits[0].atom else {
                continue;
            };
            for (lhs, rhs) in [(l, r), (r, l)] {
                let FoTerm::App(f, la) = lhs else { continue };
                let FoTerm::App(g, ra) = rhs else { continue };
                if la.len() != 2 || ra.len() != 2 || f == g || table.is_skolem(*f) {
                    continue;
                }
                let (FoTerm::App(rf0, rfa0), FoTerm::App(rf1, rfa1)) = (&ra[0], &ra[1]) else {
                    continue;
                };
                if rf0 != f || rf1 != f || rfa0.len() != 2 || rfa1.len() != 2 {
                    continue;
                }
                // Right-distributivity: f(g(X, Y), Z) = g(f(X, Z), f(Y, Z))
                let right_dist = match (&la[0], &la[1]) {
                    (FoTerm::App(lg, lga), FoTerm::Var(z)) if lg == g && lga.len() == 2 => {
                        match (&lga[0], &lga[1]) {
                            (FoTerm::Var(x), FoTerm::Var(y))
                                if x != y && y != z && x != z =>
                            {
                                rfa0[0] == FoTerm::Var(*x)
                                    && rfa0[1] == FoTerm::Var(*z)
                                    && rfa1[0] == FoTerm::Var(*y)
                                    && rfa1[1] == FoTerm::Var(*z)
                            }
                            _ => false,
                        }
                    }
                    _ => false,
                };
                // Left-distributivity: f(X, g(Y, Z)) = g(f(X, Y), f(X, Z))
                let left_dist = match (&la[0], &la[1]) {
                    (FoTerm::Var(x), FoTerm::App(lg, lga)) if lg == g && lga.len() == 2 => {
                        match (&lga[0], &lga[1]) {
                            (FoTerm::Var(y), FoTerm::Var(z))
                                if x != y && y != z && x != z =>
                            {
                                rfa0[0] == FoTerm::Var(*x)
                                    && rfa0[1] == FoTerm::Var(*y)
                                    && rfa1[0] == FoTerm::Var(*x)
                                    && rfa1[1] == FoTerm::Var(*z)
                            }
                            _ => false,
                        }
                    }
                    _ => false,
                };
                if right_dist || left_dist {
                    let fi = f.0 as usize;
                    let gi = g.0 as usize;
                    if fi < n && gi < n && self.ranks[fi] <= self.ranks[gi] {
                        self.ranks[fi] = self.ranks[gi].saturating_add(1);
                        changed = true;
                    }
                }
            }
        }
        if changed {
            self.canonicalize_ranks();
        }
    }

    /// Re-canonicalize `self.ranks` into a strict total-order permutation `0..n` so two
    /// distinct symbols can NEVER share a rank (preserves `compare_kbo`/`lpo_gt` tie soundness!).
    fn canonicalize_ranks(&mut self) {
        let n = self.ranks.len();
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&i| (self.ranks[i], i));
        for (new_rank, sym_idx) in order.into_iter().enumerate() {
            self.ranks[sym_idx] = new_rank as u32;
        }
    }

    #[inline]
    pub(super) fn rank(&self, sym: SymId) -> u32 {
        self.ranks.get(sym.0 as usize).copied().unwrap_or(sym.0)
    }

    #[inline]
    pub(super) fn weight(&self, sym: SymId) -> usize {
        self.weights.get(sym.0 as usize).copied().unwrap_or(1)
    }

    /// Register a dynamically allocated 0-ary alias constant `sym` (`sym.0 == self.ranks.len()`)
    /// with KBO weight 1 and the smallest non-FOOL precedence rank so `t = sym` always orients
    /// `t -> sym` under both KBO and LPO while preserving the strict `0..n` rank bijection.
    pub(in crate::engines::superposition) fn register_dynamic_alias(&mut self, sym: SymId) {
        debug_assert_eq!(sym.0 as usize, self.ranks.len());
        let insert_rank = self.fool_const_count.min(self.ranks.len() as u32);
        for r in &mut self.ranks {
            if *r >= insert_rank {
                *r = r.saturating_add(1);
            }
        }
        self.ranks.push(insert_rank);
        self.weights.push(1);
        self.split_preds.push(false);
        if !self.ho_structural.is_empty() {
            self.ho_structural.push(false);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{orient_eq, OrderingKind};
    use super::*;
    use crate::engines::superposition::cnf::{CnfStep, InputClauseMeta};
    use crate::engines::superposition::term::{FoLit, SymTable};
    use felix_core::CanonicalTerm;
    use std::sync::Arc;

    #[test]
    fn sort_wrapped_def_orients_left_to_right_under_tier2_lpo_def_weighted() {
        // HOL4 polymorphic definition:
        //   w(fun(A, B), pair(w(A, X), w(B, Y))) =
        //     w(fun(A, B), uncurry(w(fun(A, B), f2(w(A, X), w(B, Y)))))
        // Type variables A, B repeat on RHS (so KBO cannot orient L -> R), while
        // `apply_definitional_weights` raises `rank(pair) > max_rank(rhs)` for LPO!
        let mut table = SymTable::<u32>::new();
        let w = table.intern(CanonicalTerm::Global(1), 2);
        let fun = table.intern(CanonicalTerm::Global(2), 2);
        let uncurry = table.intern(CanonicalTerm::Global(3), 1);
        let f2 = table.intern(CanonicalTerm::Global(4), 2);
        // Make `pair` more frequent so `by_def_weighted` initially gives `pair` a LOWER rank
        // than `uncurry` and `f2`!
        let pair = table.intern(CanonicalTerm::Global(5), 2);
        let meta = table.snapshot_meta();

        let va = FoTerm::Var(VarId(0));
        let vb = FoTerm::Var(VarId(1));
        let vx = FoTerm::Var(VarId(2));
        let vy = FoTerm::Var(VarId(3));
        let ty_ab = FoTerm::app(fun, vec![va.clone(), vb.clone()]);
        let wx = FoTerm::app(w, vec![va, vx]);
        let wy = FoTerm::app(w, vec![vb, vy]);
        let lhs = FoTerm::app(
            w,
            vec![ty_ab.clone(), FoTerm::app(pair, vec![wx.clone(), wy.clone()])],
        );
        let rhs = FoTerm::app(
            w,
            vec![
                ty_ab.clone(),
                FoTerm::app(
                    uncurry,
                    vec![FoTerm::app(
                        w,
                        vec![ty_ab, FoTerm::app(f2, vec![wx, wy])],
                    )],
                ),
            ],
        );
        let inp = RawInputClause {
            lits: vec![FoLit {
                positive: true,
                atom: FoAtom::Eq(lhs.clone(), rhs.clone()),
            }],
            meta: InputClauseMeta {
                source: InputSource::Premise(0),
                root_source: InputSource::Premise(0),
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: false,
            },
        };
        let n = meta.len();
        let mut freqs = vec![1u32; n];
        freqs[pair.0 as usize] = 100; // initially lower rank than uncurry/f2
        let is_pred = vec![false; n];
        let prec = SymPrecedence::by_kind(
            SymPrecedenceKind::DefWeighted,
            &meta,
            &freqs,
            &is_pred,
            &[inp],
            true,
            false,
            false,
        );
        assert!(
            prec.rank(pair) > prec.rank(uncurry) && prec.rank(pair) > prec.rank(f2),
            "sort-wrapped def must lift rank(pair) above RHS symbols: pair={} uncurry={} f2={}",
            prec.rank(pair),
            prec.rank(uncurry),
            prec.rank(f2)
        );
        assert_eq!(
            orient_eq(OrderingKind::Lpo, &lhs, &rhs, &prec),
            Some(true),
            "LPO must orient sort-wrapped polymorphic definition left-to-right"
        );
    }
}
