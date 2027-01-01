//! Compute symbol statistics and distances from the goal for clause weighting.

use super::super::cnf::RawInputClause;
use super::super::term::{FoAtom, FoLit, FoTerm, SymId, SymMeta};
use super::index::collect_clause_syms;
use super::DISCONNECTED_DIST;

const MAX_GOAL_RADIUS: u8 = 5;

/// Symbol frequency counts, predicate flags, and BFS symbol-goal distance map
/// (adapted from `mrs-search::goal_distance`).
pub(in crate::engines::superposition) struct ProblemAnalysis {
    pub(in crate::engines::superposition) sym_freqs: Vec<u32>,
    pub(in crate::engines::superposition) is_pred: Vec<bool>,
    /// Binary predicates axiomatized as equality (`+P(X,X)` + `¬P(X,Y) ∨ +P(Y,X)`, e.g. `NUN` `id`).
    pub(in crate::engines::superposition) eq_like_preds: Vec<bool>,
    /// Structural negative-selection tier for rare (`f < 8`) unary bare-variable predicates:
    /// - `1` = structural sort/attribute guard (`+p(sk)` inhabitedness unit, OR `>= 2` pure-typing
    ///   Horn closure clauses `¬q_1(X_1) ∨ ... ∨ ¬q_k(X_k) ∨ +p(f(X_1..X_k))` without non-Horn
    ///   disqualification); strictly below non-var disequalities (`3`) and multi-arg preds (`4`).
    /// - `2` = non-Horn / disjunctive / goal-negated rare unary predicate (appears in a negative
    ///   unit `¬p(t)` or positively with a non-Skolem arg in `pos_cnt >= 2`); sits above sort
    ///   guards (`1`) and strictly below disequalities (`3`) to avoid disjunctive clause blowup.
    /// - `4` = pure-Horn rare unary domain predicate (every positive occurrence is a single-positive
    ///   Horn head); shares tier `4` with multi-arg bare-var predicates.
    pub(in crate::engines::superposition) unary_rare_tier: Vec<u8>,
    sym_dists: Vec<u8>,
    /// Non-empty only on higher-order problems with `HoApp` symbols (zero overhead on FOF):
    /// marks `HoApp` symbols so rigid-head curried spines receive Vampire `foLikeWeight()`.
    is_ho_app: Vec<bool>,
    pub(in crate::engines::superposition) has_conjecture: bool,
    pub(in crate::engines::superposition) has_eq: bool,
}

impl ProblemAnalysis {
    pub(in crate::engines::superposition) fn compute(
        inputs: &[RawInputClause],
        table: &SymMeta,
    ) -> Self {
        let n = table.len();
        let mut sym_freqs = vec![0u32; n];
        let mut is_pred = vec![false; n];
        let mut has_refl = vec![false; n];
        let mut has_symm = vec![false; n];
        let mut guard_inhabited = vec![false; n];
        let mut guard_closure_cnt = vec![0u32; n];
        let mut guard_disqualified = vec![false; n];
        let mut sym_dists = vec![DISCONNECTED_DIST; n];
        let mut has_conjecture = false;
        // Higher-order rules (`LeibnizElim`, `PosExt`/`PosPredExt`, `PrimInst` `eq2`) can
        // synthesize `FoAtom::Eq` literals in-loop from pure-predicate higher-order clauses,
        // so enable equational indexing, superposition, and conditional rewriting whenever
        // those HO templates exist (zero impact on pure FOF FNE problems).
        let ho = table.ho_meta();
        let mut has_eq = !ho.leibniz_eq1.is_empty()
            || !ho.leibniz_eq2.is_empty()
            || !ho.ext_diff.is_empty()
            || !ho.prim_eq2.is_empty();
        let mut non_conj: Vec<Vec<SymId>> = Vec::new();
        let mut buf = Vec::new();

        for inp in inputs {
            if inp.lits.len() == 1 && inp.lits[0].positive {
                if let FoAtom::Pred(p, args) = &inp.lits[0].atom {
                    if args.len() == 2 {
                        if let (FoTerm::Var(v0), FoTerm::Var(v1)) = (&args[0], &args[1]) {
                            if v0 == v1 {
                                if let Some(slot) = has_refl.get_mut(p.0 as usize) {
                                    *slot = true;
                                }
                            }
                        }
                    }
                }
            } else if inp.lits.len() == 2 && inp.lits[0].positive != inp.lits[1].positive {
                if let (FoAtom::Pred(p0, a0), FoAtom::Pred(p1, a1)) =
                    (&inp.lits[0].atom, &inp.lits[1].atom)
                {
                    if p0 == p1 && a0.len() == 2 && a1.len() == 2 {
                        if let (
                            FoTerm::Var(x0),
                            FoTerm::Var(y0),
                            FoTerm::Var(x1),
                            FoTerm::Var(y1),
                        ) = (&a0[0], &a0[1], &a1[0], &a1[1])
                        {
                            if x0 != y0 && x0 == y1 && y0 == x1 {
                                if let Some(slot) = has_symm.get_mut(p0.0 as usize) {
                                    *slot = true;
                                }
                            }
                        }
                    }
                }
            }
            let mut pos_cnt = 0usize;
            let mut only_pos_idx = None;
            for (li, l) in inp.lits.iter().enumerate() {
                if l.positive {
                    pos_cnt += 1;
                    only_pos_idx = Some(li);
                }
                match &l.atom {
                    FoAtom::Pred(p, _) => {
                        if let Some(slot) = is_pred.get_mut(p.0 as usize) {
                            *slot = true;
                        }
                    }
                    FoAtom::Eq(_, _) => has_eq = true,
                }
            }
            if inp.lits.len() == 1 && !inp.lits[0].positive {
                if let FoAtom::Pred(p, _) = &inp.lits[0].atom {
                    if let Some(slot) = guard_disqualified.get_mut(p.0 as usize) {
                        *slot = true;
                    }
                }
            } else if pos_cnt >= 2 {
                for l in &inp.lits {
                    if l.positive {
                        if let FoAtom::Pred(p, args) = &l.atom {
                            // Allow `+g_s(sk(...)) ∨ +(H(F) = H(G))` from TH0 `cong_*` axioms
                            // (Skolemized negative bounded quantifier `¬∀x. g_s(x) ⇒ ...`).
                            let is_skolem_witness_pos = args.len() == 1
                                && matches!(&args[0], FoTerm::App(s, _) if table.is_skolem(*s));
                            if !is_skolem_witness_pos {
                                if let Some(slot) = guard_disqualified.get_mut(p.0 as usize) {
                                    *slot = true;
                                }
                            }
                        }
                    }
                }
            } else if pos_cnt == 1 {
                if let Some(pi) = only_pos_idx {
                    if let FoAtom::Pred(p, p_args) = &inp.lits[pi].atom {
                        if p_args.len() == 1 && table.arity(*p) == 1 {
                            match &p_args[0] {
                                // Inhabitedness unit `+p(sk)` (0-ary Skolem or default inhabitant).
                                FoTerm::App(c, c_args)
                                    if inp.lits.len() == 1
                                        && c_args.is_empty()
                                        && (table.is_skolem(*c) || table.is_default_sym(*c)) =>
                                {
                                    if let Some(slot) = guard_inhabited.get_mut(p.0 as usize) {
                                        *slot = true;
                                    }
                                }
                                // Pure-typing Horn closure `¬q_1(X_1) ∨ ... ∨ ¬q_k(X_k) ∨ +p(f(X_1..X_k))`
                                // with `k >= 1` negative unary guards over distinct variable arguments of `f`.
                                FoTerm::App(_, f_args)
                                    if inp.lits.len() >= 2 && !f_args.is_empty() =>
                                {
                                    let mut f_vars = Vec::with_capacity(f_args.len());
                                    let mut distinct_vars = true;
                                    for a in f_args {
                                        if let FoTerm::Var(v) = a {
                                            if f_vars.contains(v) {
                                                distinct_vars = false;
                                                break;
                                            }
                                            f_vars.push(*v);
                                        } else {
                                            distinct_vars = false;
                                            break;
                                        }
                                    }
                                    if distinct_vars
                                        && inp.lits.iter().enumerate().all(|(li, l)| {
                                            li == pi
                                                || (!l.positive
                                                    && matches!(
                                                        &l.atom,
                                                        FoAtom::Pred(q, qa)
                                                            if qa.len() == 1
                                                                && table.arity(*q) == 1
                                                                && matches!(
                                                                    &qa[0],
                                                                    FoTerm::Var(v) if f_vars.contains(v)
                                                                )
                                                    ))
                                        })
                                    {
                                        if let Some(slot) = guard_closure_cnt.get_mut(p.0 as usize) {
                                            *slot = slot.saturating_add(1);
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            buf.clear();
            collect_clause_syms(&inp.lits, &mut buf);
            for &s in &buf {
                if let Some(slot) = sym_freqs.get_mut(s.0 as usize) {
                    *slot = slot.saturating_add(1);
                }
            }
            buf.sort_unstable();
            buf.dedup();
            if inp.meta.is_conjecture {
                has_conjecture = true;
                for &s in &buf {
                    if let Some(d) = sym_dists.get_mut(s.0 as usize) {
                        *d = 0;
                    }
                }
            } else if !buf.is_empty() {
                non_conj.push(buf.clone());
            }
        }

        if has_conjecture {
            let mut radius = 0u8;
            let mut remaining = non_conj;
            while radius < MAX_GOAL_RADIUS && !remaining.is_empty() {
                let next_r = radius + 1;
                let mut next_rem = Vec::new();
                let mut progress = false;
                for syms in remaining {
                    let connects = syms
                        .iter()
                        .any(|s| sym_dists.get(s.0 as usize).copied() == Some(radius));
                    if connects {
                        for s in syms {
                            if let Some(d) = sym_dists.get_mut(s.0 as usize) {
                                if *d == DISCONNECTED_DIST {
                                    *d = next_r;
                                    progress = true;
                                }
                            }
                        }
                    } else {
                        next_rem.push(syms);
                    }
                }
                if !progress {
                    break;
                }
                remaining = next_rem;
                radius = next_r;
            }
        }

        let eq_like_preds: Vec<bool> = (0..n).map(|i| has_refl[i] && has_symm[i]).collect();
        let unary_rare_tier: Vec<u8> = (0..n)
            .map(|i| {
                let sid = SymId(i as u32);
                if table.arity(sid) != 1 || table.is_structural(sid) || table.is_split_pred(sid) {
                    return 4;
                }
                if guard_inhabited[i] || (guard_closure_cnt[i] >= 2 && !guard_disqualified[i]) {
                    1
                } else if guard_disqualified[i] {
                    2
                } else {
                    4
                }
            })
            .collect();
        let is_ho_app = if ho.ho_app_by_sym.is_empty() {
            Vec::new()
        } else {
            let mut flags = vec![false; n];
            for &sym in ho.ho_app_by_sym.keys() {
                if let Some(slot) = flags.get_mut(sym.0 as usize) {
                    *slot = true;
                }
            }
            flags
        };

        Self {
            sym_freqs,
            is_pred,
            eq_like_preds,
            unary_rare_tier,
            sym_dists,
            is_ho_app,
            has_conjecture,
            has_eq,
        }
    }

    /// True iff this problem has any higher-order `HoApp` symbols (`O(1)`, false on all FOF).
    #[inline]
    pub(in crate::engines::superposition) fn has_ho_app(&self) -> bool {
        !self.is_ho_app.is_empty()
    }

    #[inline]
    pub(in crate::engines::superposition) fn ho_app_flags(&self) -> &[bool] {
        &self.is_ho_app
    }

    /// True iff any literal in `lits` contains a **flex / applied-variable** `HoApp` spine
    /// (`HoApp(X, a)` where the ultimate head is a `Var`, matching Vampire `hasAppliedVariable`
    /// in `PredicateSplitPassiveClauseContainers.cpp:524`). Rigid `HoApp(c, a)` returns `false`;
    /// pure FOF (`is_ho_app.is_empty()`) returns `false` in O(1).
    pub(in crate::engines::superposition) fn clause_has_flex_ho_app(&self, lits: &[FoLit]) -> bool {
        if self.is_ho_app.is_empty() {
            return false;
        }
        fn term_has_flex(analysis: &ProblemAnalysis, t: &FoTerm) -> bool {
            match t {
                FoTerm::Var(_) => false,
                FoTerm::App(sym, args) => {
                    if args.len() == 2
                        && analysis
                            .is_ho_app
                            .get(sym.0 as usize)
                            .copied()
                            .unwrap_or(false)
                        && !analysis.spine_is_rigid(&args[0])
                    {
                        return true;
                    }
                    args.iter().any(|a| term_has_flex(analysis, a))
                }
            }
        }
        lits.iter().any(|lit| match &lit.atom {
            FoAtom::Pred(p, args) => {
                if args.len() == 2
                    && self.is_ho_app.get(p.0 as usize).copied().unwrap_or(false)
                    && !self.spine_is_rigid(&args[0])
                {
                    return true;
                }
                args.iter().any(|a| term_has_flex(self, a))
            }
            FoAtom::Eq(l, r) => term_has_flex(self, l) || term_has_flex(self, r),
        })
    }

    /// True iff `t` is a rigid-headed application spine through `HoApp` (ultimate head is not a `Var`).
    #[inline]
    fn spine_is_rigid(&self, mut t: &FoTerm) -> bool {
        loop {
            match t {
                FoTerm::Var(_) => return false,
                FoTerm::App(sym, args) => {
                    if args.len() == 2
                        && self.is_ho_app.get(sym.0 as usize).copied().unwrap_or(false)
                    {
                        t = &args[0];
                    } else {
                        return true;
                    }
                }
            }
        }
    }

    #[inline]
    fn fo_like_term_weight(&self, t: &FoTerm) -> usize {
        match t {
            FoTerm::Var(_) => 1,
            FoTerm::App(sym, args) => {
                let is_rigid_ho = args.len() == 2
                    && self.is_ho_app.get(sym.0 as usize).copied().unwrap_or(false)
                    && self.spine_is_rigid(&args[0]);
                let mut w = usize::from(!is_rigid_ho);
                for a in args {
                    w += self.fo_like_term_weight(a);
                }
                w
            }
        }
    }

    /// Vampire `Clause::foLikeWeight()`: on pure FOF problems returns `std_weight` in O(1);
    /// on HO problems strips the spurious `+1` cost of every `@` (`HoApp`) node along a
    /// rigid-head curried spine `h @ a₁ @ ... @ aₙ` while keeping full weight on flex heads.
    #[inline]
    pub(in crate::engines::superposition) fn fo_like_clause_weight(
        &self,
        lits: &[FoLit],
        std_weight: usize,
    ) -> usize {
        if self.is_ho_app.is_empty() {
            return std_weight;
        }
        let mut w = 0usize;
        for lit in lits {
            match &lit.atom {
                FoAtom::Pred(p, args) => {
                    let is_rigid_ho = args.len() == 2
                        && self.is_ho_app.get(p.0 as usize).copied().unwrap_or(false)
                        && self.spine_is_rigid(&args[0]);
                    w += usize::from(!is_rigid_ho);
                    for a in args {
                        w += self.fo_like_term_weight(a);
                    }
                }
                FoAtom::Eq(l, r) => {
                    w += 1 + self.fo_like_term_weight(l) + self.fo_like_term_weight(r);
                }
            }
        }
        w.max(1)
    }

    pub(in crate::engines::superposition) fn goal_weight(
        &self,
        lits: &[FoLit],
        deriv_dist: u8,
        std_weight: usize,
    ) -> usize {
        if !self.has_conjecture {
            return self.fo_like_clause_weight(lits, std_weight);
        }
        let mut gw = lits.len();
        for lit in lits {
            match &lit.atom {
                FoAtom::Pred(p, args) => {
                    let is_rigid_ho = !self.is_ho_app.is_empty()
                        && args.len() == 2
                        && self.is_ho_app.get(p.0 as usize).copied().unwrap_or(false)
                        && self.spine_is_rigid(&args[0]);
                    if !is_rigid_ho {
                        gw += self.sym_cost(*p);
                    }
                    for a in args {
                        gw += self.term_goal_weight(a);
                    }
                }
                FoAtom::Eq(l, r) => {
                    gw += 1 + self.term_goal_weight(l) + self.term_goal_weight(r);
                }
            }
        }
        // Vampire-style non-goal weight coefficient (`nwc`) + soft SInE-to-age (`s2a`) penalty:
        // prioritize conjecture-descended clauses and nearby SInE levels over far/disconnected axioms.
        if deriv_dist == 0 {
            gw
        } else if deriv_dist == 1 {
            gw.saturating_mul(3) / 2
        } else if deriv_dist <= 6 {
            gw.saturating_mul(2)
                .saturating_add((deriv_dist as usize) * 4)
        } else {
            gw.saturating_mul(3).saturating_add(24)
        }
    }

    #[inline]
    fn term_goal_weight(&self, t: &FoTerm) -> usize {
        match t {
            FoTerm::Var(_) => 1,
            FoTerm::App(f, args) => {
                let is_rigid_ho = !self.is_ho_app.is_empty()
                    && args.len() == 2
                    && self.is_ho_app.get(f.0 as usize).copied().unwrap_or(false)
                    && self.spine_is_rigid(&args[0]);
                let mut w = if is_rigid_ho { 0 } else { self.sym_cost(*f) };
                for a in args {
                    w += self.term_goal_weight(a);
                }
                w
            }
        }
    }

    #[inline]
    pub(in crate::engines::superposition) fn sym_dist(&self, sym: SymId) -> u8 {
        self.sym_dists
            .get(sym.0 as usize)
            .copied()
            .unwrap_or(DISCONNECTED_DIST)
    }

    #[inline]
    fn sym_cost(&self, sym: SymId) -> usize {
        match self.sym_dists.get(sym.0 as usize).copied() {
            Some(0) => 1,
            Some(1) => 2,
            Some(2) => 3,
            _ => 4,
        }
    }

    /// Register a dynamically allocated 0-ary conjecture-witness alias constant (`dist = 0`).
    pub(in crate::engines::superposition) fn register_dynamic_alias(&mut self) {
        self.sym_freqs.push(1);
        self.is_pred.push(false);
        self.eq_like_preds.push(false);
        self.unary_rare_tier.push(4);
        self.sym_dists.push(0);
        if !self.is_ho_app.is_empty() {
            self.is_ho_app.push(false);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::term::{SymTable, VarId, SORT_SET};
    use felix_core::CanonicalTerm;

    #[test]
    fn fo_like_clause_weight_strips_rigid_ho_spine_and_keeps_flex_and_fof_fast() {
        // 1. Pure FOF: `is_ho_app` is empty and returns `std_weight` directly.
        let mut fof_table: SymTable<u32> = SymTable::new();
        let p = fof_table.intern(CanonicalTerm::Global(1), 1);
        let a = fof_table.intern(CanonicalTerm::Global(2), 0);
        let fof_meta = fof_table.snapshot_meta();
        let fof_analysis = ProblemAnalysis::compute(&[], &fof_meta);
        assert!(fof_analysis.is_ho_app.is_empty());
        let fof_lits = [FoLit {
            positive: true,
            atom: FoAtom::pred(p, vec![FoTerm::constant(a)]),
        }];
        assert_eq!(fof_analysis.fo_like_clause_weight(&fof_lits, 42), 42);

        // 2. HO problem with `HoApp`: rigid spine `h @ a @ b` strips both `@` costs (weight 3),
        // while flex spine `X @ a @ b` keeps full `@` cost (weight 5).
        let mut ho_table: SymTable<u32> = SymTable::new();
        let _ = ho_table.intern_sort(&felix_core::CoreType::arrow(
            felix_core::CoreType::Set,
            felix_core::CoreType::Set,
        ));
        let ho_app = ho_table.intern_ho_app(SORT_SET, SORT_SET);
        let h = ho_table.intern(CanonicalTerm::Global(10), 0);
        let c1 = ho_table.intern(CanonicalTerm::Global(11), 0);
        let c2 = ho_table.intern(CanonicalTerm::Global(12), 0);
        let ho_meta = ho_table.snapshot_meta();
        let ho_analysis = ProblemAnalysis::compute(&[], &ho_meta);
        assert!(!ho_analysis.is_ho_app.is_empty());

        let rigid = FoTerm::app(
            ho_app,
            vec![
                FoTerm::app(ho_app, vec![FoTerm::constant(h), FoTerm::constant(c1)]),
                FoTerm::constant(c2),
            ],
        );
        let flex = FoTerm::app(
            ho_app,
            vec![
                FoTerm::app(ho_app, vec![FoTerm::Var(VarId(0)), FoTerm::constant(c1)]),
                FoTerm::constant(c2),
            ],
        );
        let rigid_lit = [FoLit {
            positive: true,
            atom: FoAtom::Eq(rigid, FoTerm::constant(c1)),
        }];
        let flex_lit = [FoLit {
            positive: true,
            atom: FoAtom::Eq(flex, FoTerm::constant(c1)),
        }];
        // Eq (+1) + rigid(h, c1, c2 = 3) + c1 (+1) = 5 (vs raw weight 7).
        assert_eq!(ho_analysis.fo_like_clause_weight(&rigid_lit, 7), 5);
        // Eq (+1) + flex(@, @, X, c1, c2 = 5) + c1 (+1) = 7.
        assert_eq!(ho_analysis.fo_like_clause_weight(&flex_lit, 7), 7);
    }

    #[test]
    fn sort_guard_preds_detects_typing_closures_and_excludes_goal_or_disjunctive_domain_preds() {
        use crate::engines::superposition::cnf::{CnfStep, InputClauseMeta, InputSource};
        use std::sync::Arc;

        let mut table: SymTable<u32> = SymTable::new();
        let g_s0 = table.intern(CanonicalTerm::Global(1), 1); // pure typing closure -> sort guard
        let g_s1 = table.intern(CanonicalTerm::Global(2), 1); // Skolem inhabitedness -> sort guard
        let dom_neg_unit = table.intern(CanonicalTerm::Global(3), 1); // negated unit goal -> NOT guard
        let dom_disj = table.intern(CanonicalTerm::Global(4), 1); // multi-pos clause -> NOT guard
        let dom_plain = table.intern(CanonicalTerm::Global(5), 1); // no typing witness -> NOT guard
        let pair_f = table.intern(CanonicalTerm::Global(6), 2);
        let unary_f = table.intern(CanonicalTerm::Global(8), 1);
        let c0 = table.intern(CanonicalTerm::Global(7), 0);
        let sk0 = table.intern_skolem(
            felix_core::CoreType::Set,
            Vec::new(),
            true,
            crate::engines::superposition::term::ProtoTerm::Closed(CanonicalTerm::Truth),
        );
        let sk1 = table.intern_skolem(
            felix_core::CoreType::Set,
            vec![SORT_SET],
            false,
            crate::engines::superposition::term::ProtoTerm::Closed(CanonicalTerm::Truth),
        );
        let meta = table.snapshot_meta();
        let mk = |lits: Vec<FoLit>| RawInputClause {
            lits,
            meta: InputClauseMeta {
                source: InputSource::Hyp(0),
                root_source: InputSource::Hyp(0),
                step: Arc::new(CnfStep::Leaf),
                is_conjecture: false,
            },
        };
        let x = FoTerm::Var(VarId(0));
        let y = FoTerm::Var(VarId(1));
        let inputs = vec![
            // Two pure typing closures for `g_s0` (`>= 2` closures -> sort guard)
            mk(vec![
                FoLit {
                    positive: false,
                    atom: FoAtom::pred(g_s0, [x.clone()]),
                },
                FoLit {
                    positive: false,
                    atom: FoAtom::pred(g_s1, [y.clone()]),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(g_s0, [FoTerm::app(pair_f, [x.clone(), y.clone()])]),
                },
            ]),
            mk(vec![
                FoLit {
                    positive: false,
                    atom: FoAtom::pred(g_s0, [x.clone()]),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(g_s0, [FoTerm::app(unary_f, [x.clone()])]),
                },
            ]),
            // `+g_s1(sk0)` inhabitedness unit + TH0 `cong_*` clause `+g_s1(sk1(X)) ∨ +(X = c0)`
            // -> Skolem-arg positive occurrence in `pos_cnt == 2` MUST NOT disqualify `g_s1`!
            mk(vec![FoLit {
                positive: true,
                atom: FoAtom::pred(g_s1, [FoTerm::constant(sk0)]),
            }]),
            mk(vec![
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(g_s1, [FoTerm::app(sk1, [x.clone()])]),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::Eq(x.clone(), FoTerm::constant(c0)),
                },
            ]),
            // Single closure `¬dom_plain(X) ∨ +dom_plain(unary_f(X))` (only 1 closure, no inhabitedness)
            // -> ZFC domain predicate MUST NOT be classified as a sort guard!
            mk(vec![
                FoLit {
                    positive: false,
                    atom: FoAtom::pred(dom_plain, [x.clone()]),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(dom_plain, [FoTerm::app(unary_f, [x.clone()])]),
                },
            ]),
            // `¬g_s0(X) ∨ +dom_disj(X) ∨ +dom_disj(unary_f(X))` -> `g_s0` negative stays valid; `dom_disj` tier 2!
            mk(vec![
                FoLit {
                    positive: false,
                    atom: FoAtom::pred(g_s0, [x.clone()]),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(dom_disj, [x.clone()]),
                },
                FoLit {
                    positive: true,
                    atom: FoAtom::pred(dom_disj, [FoTerm::app(unary_f, [x.clone()])]),
                },
            ]),
            // `+dom_disj(c0)` -> non-Skolem multi-positive appearance above makes `dom_disj` tier 2
            mk(vec![FoLit {
                positive: true,
                atom: FoAtom::pred(dom_disj, [FoTerm::constant(c0)]),
            }]),
            // `¬dom_neg_unit(c0)` -> negative unit without inhabitedness makes `dom_neg_unit` tier 2
            mk(vec![FoLit {
                positive: false,
                atom: FoAtom::pred(dom_neg_unit, [FoTerm::constant(c0)]),
            }]),
        ];

        let analysis = ProblemAnalysis::compute(&inputs, &meta);
        assert_eq!(analysis.unary_rare_tier[g_s0.0 as usize], 1);
        assert_eq!(analysis.unary_rare_tier[g_s1.0 as usize], 1);
        assert_eq!(analysis.unary_rare_tier[dom_neg_unit.0 as usize], 2);
        assert_eq!(analysis.unary_rare_tier[dom_disj.0 as usize], 2);
        assert_eq!(analysis.unary_rare_tier[dom_plain.0 as usize], 4);
    }
}
