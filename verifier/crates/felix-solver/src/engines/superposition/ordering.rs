//! Term reduction orderings (KBO and LPO), symbol precedences, and complete
//! literal selection strategies (adapted from `mrs-calculus`).

use std::cmp::{Ordering, Reverse};

use super::term::{FoArgs, FoAtom, FoLit, FoTerm, SymId, VarId};
use lpo::Node;

mod lpo;
mod precedence;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OrderingKind {
    Kbo,
    Lpo,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SymPrecedenceKind {
    DefWeighted,
    InvFreq,
    Frequency,
    Arity,
    InvArity,
    ConstMax,
    Occurrence,
    /// Vampire `sp=unary_first`: unary non-Skolem symbols maximal, ties by `Reverse(freq)`,
    /// `arity`, `s.0` (orients unary inverses/negations/sort projections cleanly).
    #[cfg_attr(not(test), allow(dead_code))]
    UnaryFirst,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LitSelection {
    /// Pure Bachmair–Ganzinger maximal literal selection (`NoSelection`).
    /// Turns definitional set-theory axioms (`x ∈ A → x ∈ A ∪ B`) into
    /// terminating backward-unfolding steps without forward term blowup.
    Maximal,
    /// Select single heaviest negative literal; if all positive, select maximal literals.
    MaxNegative,
    /// Vampire-style `BestNegEq` (complete): pick the single most selective negative literal
    /// (preferring ground non-equality predicates, then non-equality predicates with rarest
    /// head / fewest distinct variables, avoiding `X != Y` unless no better negative literal exists).
    BestNegEq,
    /// Vampire `ott+1011`-style lookahead selection (complete): among all negative literals,
    /// pick the one with the fewest active resolution partners (0 partners immediately silences
    /// the clause!), breaking ties by `BestNegEq` specificity.
    Lookahead,
    /// Vampire `s=1010/1011`-style rare-predicate negative selection (complete): prioritizes
    /// negative literals with the RAREST predicate head (`Reverse(freq)`) strictly ahead of
    /// variable count (`Reverse(vars.len())`), preventing ubiquitous 1-var type guards
    /// (`¬v1_relat_1(X)`, `¬m1_subset_1(X, Y)`) from drowning rare domain predicates.
    RareNeg,
    /// Select up to 2 negative literals (or heaviest if >2); if all positive, select maximal.
    AllNegative,
    /// Complete hybrid selection (Bachmair–Ganzinger): selects via `Lookahead` whenever the
    /// clause is all-negative OR has a negative literal alongside a positive literal containing
    /// a Skolem symbol (unpacking existential axioms forward without backward Skolem blowup),
    /// and selects `maximal_literals` otherwise (enabling backward chaining on Skolem-free defs).
    MaximalNonSkolem,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum TermCmp {
    Greater,
    Less,
    Equal,
    Incomparable,
    /// No orientation was proved within the local comparison limit.
    BudgetExhausted,
}

/// Dense O(1) precedence + admissible KBO symbol-weight table (`weights[s] >= 1`, `w_var = 1`).
#[derive(Clone, Debug)]
pub(super) struct SymPrecedence {
    ranks: Vec<u32>,
    weights: Vec<usize>,
    uniform_weights: bool,
    split_preds: Vec<bool>,
    /// Non-empty only on HO/FOOL problems: marks `HoApp` and `PropTrue` (`is_structural && arity >= 1`).
    ho_structural: Vec<bool>,
    /// Number of lowest-ranked FOOL constants (`top`/`bot`), so dynamically allocated alias
    /// constants receive the minimum non-FOOL rank (strictly below every non-FOOL function).
    fool_const_count: u32,
}

impl SymPrecedence {
    #[inline]
    pub(super) fn is_split_pred(&self, id: SymId) -> bool {
        self.split_preds.get(id.0 as usize).copied().unwrap_or(false)
    }

    #[inline]
    pub(super) fn is_ho_structural(&self, id: SymId) -> bool {
        self.ho_structural
            .get(id.0 as usize)
            .copied()
            .unwrap_or(false)
    }
}

/// Stack-backed variable-balance accumulator for zero-allocation KBO on <= 24 distinct vars.
struct VarDiffs {
    inline: [(VarId, i32); 24],
    len: usize,
    overflow: Vec<(VarId, i32)>,
}

impl VarDiffs {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [(VarId(0), 0); 24],
            len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn add(&mut self, v: VarId, delta: i32) {
        for (k, c) in &mut self.inline[..self.len] {
            if *k == v {
                *c += delta;
                return;
            }
        }
        if self.len < 24 {
            self.inline[self.len] = (v, delta);
            self.len += 1;
            return;
        }
        for (k, c) in &mut self.overflow {
            if *k == v {
                *c += delta;
                return;
            }
        }
        self.overflow.push((v, delta));
    }

    #[inline]
    fn signs(&self) -> (bool, bool) {
        let mut all_nonneg = true;
        let mut all_nonpos = true;
        for &(_, c) in &self.inline[..self.len] {
            if c < 0 {
                all_nonneg = false;
            }
            if c > 0 {
                all_nonpos = false;
            }
            if !all_nonneg && !all_nonpos {
                return (false, false);
            }
        }
        for &(_, c) in &self.overflow {
            if c < 0 {
                all_nonneg = false;
            }
            if c > 0 {
                all_nonpos = false;
            }
            if !all_nonneg && !all_nonpos {
                return (false, false);
            }
        }
        (all_nonneg, all_nonpos)
    }
}

fn weight_and_vars(term: &FoTerm, prec: &SymPrecedence, diffs: &mut VarDiffs, sign: i32) -> usize {
    if prec.uniform_weights && term.is_ground() {
        return term.weight();
    }
    match term {
        FoTerm::Var(v) => {
            diffs.add(*v, sign);
            1
        }
        FoTerm::App(sym, args) => {
            let mut w = prec.weight(*sym);
            for a in args {
                w += weight_and_vars(a, prec, diffs, sign);
            }
            w
        }
    }
}

fn weight_and_vars_app(
    sym: SymId,
    args: &[FoTerm],
    prec: &SymPrecedence,
    diffs: &mut VarDiffs,
    sign: i32,
) -> usize {
    let mut w = prec.weight(sym);
    for a in args {
        w += weight_and_vars(a, prec, diffs, sign);
    }
    w
}

/// Fast zero-allocation weighted Knuth–Bendix Ordering with admissible `SymPrecedence`.
pub(super) fn compare_kbo(s: &FoTerm, t: &FoTerm, prec: &SymPrecedence) -> TermCmp {
    if s == t {
        return TermCmp::Equal;
    }
    if prec.uniform_weights && s.is_ground() && t.is_ground() {
        match s.weight().cmp(&t.weight()) {
            Ordering::Greater => return TermCmp::Greater,
            Ordering::Less => return TermCmp::Less,
            Ordering::Equal => {}
        }
    } else {
        let mut diffs = VarDiffs::new();
        let ws = weight_and_vars(s, prec, &mut diffs, 1);
        let wt = weight_and_vars(t, prec, &mut diffs, -1);
        let (all_nonneg, all_nonpos) = diffs.signs();

        if all_nonneg && ws > wt {
            return TermCmp::Greater;
        }
        if all_nonpos && wt > ws {
            return TermCmp::Less;
        }
        if ws != wt || !all_nonneg || !all_nonpos {
            return TermCmp::Incomparable;
        }
    }
    match (s, t) {
        (FoTerm::App(f, a1), FoTerm::App(g, a2)) => match prec.rank(*f).cmp(&prec.rank(*g)) {
            Ordering::Greater => TermCmp::Greater,
            Ordering::Less => TermCmp::Less,
            Ordering::Equal => {
                if f != g {
                    return TermCmp::Incomparable;
                }
                for (x, y) in a1.iter().zip(a2.iter()) {
                    let c = compare_kbo(x, y, prec);
                    if c != TermCmp::Equal {
                        return c;
                    }
                }
                TermCmp::Equal
            }
        },
        _ => TermCmp::Incomparable,
    }
}

/// Zero-clone KBO comparison of two predicate applications `pa(aa)` vs `pb(ab)`.
fn compare_kbo_apps(
    f: SymId,
    a1: &FoArgs,
    g: SymId,
    a2: &FoArgs,
    prec: &SymPrecedence,
) -> TermCmp {
    if f == g && a1 == a2 {
        return TermCmp::Equal;
    }
    if prec.uniform_weights && a1.is_ground() && a2.is_ground() {
        let ws = 1 + a1.cached_weight() as usize;
        let wt = 1 + a2.cached_weight() as usize;
        match ws.cmp(&wt) {
            Ordering::Greater => return TermCmp::Greater,
            Ordering::Less => return TermCmp::Less,
            Ordering::Equal => {}
        }
    } else {
        let mut diffs = VarDiffs::new();
        let ws = weight_and_vars_app(f, a1, prec, &mut diffs, 1);
        let wt = weight_and_vars_app(g, a2, prec, &mut diffs, -1);
        let (all_nonneg, all_nonpos) = diffs.signs();
        if all_nonneg && ws > wt {
            return TermCmp::Greater;
        }
        if all_nonpos && wt > ws {
            return TermCmp::Less;
        }
        if ws != wt || !all_nonneg || !all_nonpos {
            return TermCmp::Incomparable;
        }
    }
    match prec.rank(f).cmp(&prec.rank(g)) {
        Ordering::Greater => TermCmp::Greater,
        Ordering::Less => TermCmp::Less,
        Ordering::Equal => {
            if f != g {
                return TermCmp::Incomparable;
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                let c = compare_kbo(x, y, prec);
                if c != TermCmp::Equal {
                    return c;
                }
            }
            TermCmp::Equal
        }
    }
}

struct SmallVars {
    inline: [VarId; 16],
    len: usize,
    overflow: Vec<VarId>,
}

impl SmallVars {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [VarId(0); 16],
            len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len + self.overflow.len()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn contains(&self, v: VarId) -> bool {
        self.inline[..self.len].contains(&v) || self.overflow.contains(&v)
    }

    #[inline]
    fn insert(&mut self, v: VarId) {
        if self.contains(v) {
            return;
        }
        if self.len < 16 {
            self.inline[self.len] = v;
            self.len += 1;
        } else {
            self.overflow.push(v);
        }
    }

    #[inline]
    fn is_subset_of(&self, other: &Self) -> bool {
        self.inline[..self.len].iter().all(|&v| other.contains(v))
            && self.overflow.iter().all(|&v| other.contains(v))
    }
}

fn collect_vars_small_set(term: &FoTerm, out: &mut SmallVars) {
    if term.is_ground() {
        return;
    }
    match term {
        FoTerm::Var(v) => out.insert(*v),
        FoTerm::App(_, args) => {
            for a in args {
                collect_vars_small_set(a, out);
            }
        }
    }
}

pub(super) fn compare_terms(
    kind: OrderingKind,
    s: &FoTerm,
    t: &FoTerm,
    prec: &SymPrecedence,
) -> TermCmp {
    match kind {
        OrderingKind::Kbo => compare_kbo(s, t, prec),
        OrderingKind::Lpo => lpo::compare(s, t, prec),
    }
}

/// Check if an equality `l = r` can be oriented strictly (`l ≻ r` => `Some(true)`, `r ≻ l` => `Some(false)`).
pub(super) fn orient_eq(
    kind: OrderingKind,
    l: &FoTerm,
    r: &FoTerm,
    prec: &SymPrecedence,
) -> Option<bool> {
    match compare_terms(kind, l, r, prec) {
        TermCmp::Greater => Some(true),
        TermCmp::Less => Some(false),
        TermCmp::Equal | TermCmp::Incomparable | TermCmp::BudgetExhausted => None,
    }
}

/// True iff `term` is a flex variable head `Var` or curried `HoApp(...HoApp(Var, _)..., _)`.
#[inline]
fn is_flex_ho_term(term: &FoTerm, prec: &SymPrecedence) -> bool {
    let mut cur = term;
    while let FoTerm::App(sym, args) = cur {
        if args.len() == 2 && prec.is_ho_structural(*sym) {
            cur = &args[0];
        } else {
            return false;
        }
    }
    matches!(cur, FoTerm::Var(_))
}

/// True iff `atom` is a flex higher-order predicate literal (`HoApp(...Var..., _)` or
/// `PropTrue(Var)` / `PropTrue(HoApp(...Var..., _))`). Selecting such literals ahead of rigid
/// negative predicates causes massive unification blowups (Vampire/Zipperposition).
#[inline]
fn is_flex_ho_atom(atom: &FoAtom, prec: &SymPrecedence) -> bool {
    if prec.ho_structural.is_empty() {
        return false;
    }
    match atom {
        FoAtom::Pred(p, args) if prec.is_ho_structural(*p) => match args.as_slice() {
            [a0] => is_flex_ho_term(a0, prec),
            [f, _] => is_flex_ho_term(f, prec),
            _ => false,
        },
        _ => false,
    }
}

/// Specificity score for negative literal selection (`BestNegEq` / `Lookahead` tie-breaker).
/// Higher tuple is MORE selective (fewer branching inferences):
/// - Ground non-equality > non-ground rigid non-equality > non-var disequality > var disequality / var eq-like / flex HO predicate
/// - Fewer distinct variables > rarer predicate symbol > heavier literal.
fn neg_lit_specificity(
    lit: &FoLit,
    prec: &SymPrecedence,
    sym_freqs: &[u32],
    eq_like_preds: &[bool],
    unary_rare_tier: &[u8],
) -> (u8, Reverse<usize>, Reverse<u32>, usize) {
    let mut vars = SmallVars::new();
    let (tier, freq) = match &lit.atom {
        FoAtom::Pred(p, args) => {
            for a in args {
                collect_vars_small_set(a, &mut vars);
            }
            let f = sym_freqs.get(p.0 as usize).copied().unwrap_or(0);
            let is_eq_like = eq_like_preds.get(p.0 as usize).copied().unwrap_or(false);
            let t = if prec.is_split_pred(*p) || is_flex_ho_atom(&lit.atom, prec) {
                0
            } else if vars.is_empty() {
                6
            } else if is_eq_like
                && args.len() == 2
                && (matches!(args[0], FoTerm::Var(_)) || matches!(args[1], FoTerm::Var(_)))
            {
                0
            } else if args.len() == 1 && matches!(args[0], FoTerm::Var(_)) {
                // Structural sort-guard / non-Horn unary separation:
                // - tier 6 = ground pred, tier 5 = compound non-ground pred / ground diseq,
                // - tier 4 = multi-arg bare-var pred (`¬R(X, Y)`) OR rare (`f < 8`) pure-Horn
                //   unary domain pred (`unary_rare_tier[p] == 4`),
                // - tier 3 = non-var disequality (`f(X) != g(Y)`),
                // - tier 2 = rare (`f < 8`) non-Horn / disjunctive unary pred (`unary_rare_tier[p] == 2`),
                // - tier 1 = structural sort/attribute guards (`unary_rare_tier[p] == 1`) OR
                //   high-freq (`f >= 8`) unary bare-var predicates.
                if f >= 8 {
                    1
                } else {
                    unary_rare_tier.get(p.0 as usize).copied().unwrap_or(4)
                }
            } else if args.iter().any(|a| !matches!(a, FoTerm::Var(_))) {
                // Structured / compound non-ground predicate (e.g. `¬theorem(implies(Y, X))`,
                // `¬R(f(X), Y)`): strictly preferred over all-bare-variable predicates!
                5
            } else {
                4
            };
            (t, f)
        }
        FoAtom::Eq(l, r) => {
            collect_vars_small_set(l, &mut vars);
            collect_vars_small_set(r, &mut vars);
            let both_nonvar = !matches!(l, FoTerm::Var(_)) && !matches!(r, FoTerm::Var(_));
            let t = if vars.is_empty() {
                5
            } else if both_nonvar {
                3
            } else {
                0
            };
            (t, u32::MAX)
        }
    };
    (tier, Reverse(vars.len()), Reverse(freq), lit.weight())
}

/// Returns true when every negative literal in `lits` is a non-equality predicate literal
/// strictly dominated by some positive literal that strictly contains all its variables
/// (e.g. `¬in(X, A) ∨ in(X, unions(pairset(A, B)))` or `¬in(X, B) ∨ in(X, insert(A, B))`).
/// Selecting such a negative literal causes unbounded free-variable forward explosion;
/// falling back to `maximal_literals` (`S(C) = ∅`) is 100% refutationally complete and
/// chains backward on the richer positive head instead.
/// Returns `true` iff `t` contains a **non-ground** Skolem application `sk(...X...)`
/// (an existential generator, as opposed to a derived ground Skolem witness `sk(c0, c1)`
/// which cannot cause backward non-ground Skolem explosion!).
fn term_contains_nonground_skolem(t: &FoTerm, is_skolem: &[bool]) -> bool {
    if t.is_ground() {
        return false;
    }
    match t {
        FoTerm::Var(_) => false,
        FoTerm::App(s, args) => {
            if is_skolem.get(s.0 as usize).copied().unwrap_or(false) {
                return true;
            }
            args.iter()
                .any(|a| term_contains_nonground_skolem(a, is_skolem))
        }
    }
}

fn lit_contains_nonground_skolem(lit: &FoLit, is_skolem: &[bool]) -> bool {
    match &lit.atom {
        FoAtom::Pred(p, args) => {
            if is_skolem.get(p.0 as usize).copied().unwrap_or(false) && !lit.atom.is_ground() {
                return true;
            }
            args.iter()
                .any(|a| term_contains_nonground_skolem(a, is_skolem))
        }
        FoAtom::Eq(l, r) => {
            term_contains_nonground_skolem(l, is_skolem)
                || term_contains_nonground_skolem(r, is_skolem)
        }
    }
}

fn lit_vars_small(lit: &FoLit) -> SmallVars {
    let mut sv = SmallVars::new();
    match &lit.atom {
        FoAtom::Pred(_, args) => {
            for a in args {
                collect_vars_small_set(a, &mut sv);
            }
        }
        FoAtom::Eq(l, r) => {
            collect_vars_small_set(l, &mut sv);
            collect_vars_small_set(r, &mut sv);
        }
    }
    sv
}

fn all_negs_dominated_with_extra_vars(
    kind: OrderingKind,
    lits: &[FoLit],
    prec: &SymPrecedence,
    relaxed_dom: u8,
    is_skolem: &[bool],
    is_tier2: bool,
) -> bool {
    let mut saw_neg = false;
    let mut saw_pos = false;
    for l in lits {
        if l.positive {
            saw_pos = true;
        } else {
            saw_neg = true;
            if let FoAtom::Eq(el, er) = &l.atom {
                if relaxed_dom == 0 || matches!(el, FoTerm::Var(_)) || matches!(er, FoTerm::Var(_))
                {
                    return false;
                }
            }
        }
    }
    if !saw_neg || !saw_pos {
        return false;
    }
    let lit_vars = lit_vars_small;
    let mut neg_cnt = 0usize;
    let mut pos_cnt = 0usize;
    let mut only_pos: Option<&FoLit> = None;
    for l in lits {
        if l.positive {
            pos_cnt += 1;
            only_pos = Some(l);
        } else {
            neg_cnt += 1;
        }
    }
    // Wide guarded Horn record/algebra clauses (`>= 5` negative predicate guards + 1 positive
    // compound head strictly containing every negative guard's variables): falling back to
    // `maximal_literals` (`S(C) = ∅`, 100% complete) binds all variables in one unification
    // step on the rich positive head instead of exploding N^k guard combinations!
    // Never deselect negative guards on Skolemized existential unpacking clauses in Tier-2.
    let wide_neg_thresh = if relaxed_dom >= 1 { 3 } else { 5 };
    let allow_eq_vars = relaxed_dom >= 2;
    let guard_skolem_pos = is_tier2 && relaxed_dom >= 3;
    if neg_cnt >= wide_neg_thresh && pos_cnt == 1 {
        if let Some(pos) = only_pos {
            if !guard_skolem_pos || !lit_contains_nonground_skolem(pos, is_skolem) {
                let pv = lit_vars(pos);
                let p_cnt = pv.len + pv.overflow.len();
                let pos_has_compound = match &pos.atom {
                    FoAtom::Pred(_, args) => args
                        .iter()
                        .any(|a| matches!(a, FoTerm::App(_, sub) if !sub.is_empty())),
                    FoAtom::Eq(l, r) => {
                        matches!(l, FoTerm::App(_, sub) if !sub.is_empty())
                            || matches!(r, FoTerm::App(_, sub) if !sub.is_empty())
                    }
                };
                if pos_has_compound
                    && p_cnt >= 3
                    && lits.iter().filter(|l| !l.positive).all(|neg| {
                        let nv = lit_vars(neg);
                        let n_cnt = nv.len + nv.overflow.len();
                        (if allow_eq_vars {
                            p_cnt >= n_cnt
                        } else {
                            p_cnt > n_cnt
                        }) && nv.is_subset_of(&pv)
                    })
                {
                    return true;
                }
            }
        }
    }
    for neg in lits.iter().filter(|l| !l.positive) {
        let nv = lit_vars(neg);
        let n_cnt = nv.len + nv.overflow.len();
        let dominated = lits.iter().any(|pos| {
            if !pos.positive {
                return false;
            }
            if guard_skolem_pos && lit_contains_nonground_skolem(pos, is_skolem) {
                return false;
            }
            let pv = lit_vars(pos);
            let p_cnt = pv.len + pv.overflow.len();
            (if allow_eq_vars {
                p_cnt >= n_cnt
            } else {
                p_cnt > n_cnt
            }) && nv.is_subset_of(&pv)
                && atom_strictly_greater(kind, &pos.atom, &neg.atom, prec)
        });
        if !dominated {
            return false;
        }
    }
    true
}

/// Complete literal selection according to `LitSelection`, with optional partner-count
/// lookahead (Vampire `ott+1011`) and symbol-frequency specificity (`BestNegEq`).
#[allow(clippy::too_many_arguments)]
pub(super) fn select_literals<F>(
    kind: OrderingKind,
    sel_policy: LitSelection,
    lits: &[FoLit],
    prec: &SymPrecedence,
    sym_freqs: &[u32],
    eq_like_preds: &[bool],
    unary_rare_tier: &[u8],
    relaxed_dom: u8,
    is_skolem: &[bool],
    is_tier2: bool,
    mut partner_count: F,
) -> Vec<usize>
where
    F: FnMut(&FoLit) -> usize,
{
    if lits.len() <= 1 {
        return (0..lits.len()).collect();
    }

    if sel_policy == LitSelection::MaximalNonSkolem {
        let has_neg = lits.iter().any(|l| !l.positive);
        let has_pos = lits.iter().any(|l| l.positive);
        let has_pos_skolem = has_pos
            && lits
                .iter()
                .any(|l| l.positive && lit_contains_nonground_skolem(l, is_skolem));
        // Positive-Skolem self-loop guard (100% refutationally complete): on a 2-lit
        // same-predicate clause `¬P(ū) ∨ +P(sk(ū))` with `pos ≻ neg`, fall back to
        // `maximal_literals` (`+P(sk(ū))`) to prevent unbounded 2^k forward Skolem trees!
        let is_pos_skolem_self_loop = lits.len() == 2 && has_neg && has_pos_skolem && {
            let (neg, pos) = if !lits[0].positive {
                (&lits[0], &lits[1])
            } else {
                (&lits[1], &lits[0])
            };
            match (&neg.atom, &pos.atom) {
                (FoAtom::Pred(np, _), FoAtom::Pred(pp, _)) if np == pp => {
                    let nv = lit_vars_small(neg);
                    let pv = lit_vars_small(pos);
                    nv.is_subset_of(&pv) && atom_strictly_greater(kind, &pos.atom, &neg.atom, prec)
                }
                _ => false,
            }
        };
        if has_neg && (!has_pos || (has_pos_skolem && !is_pos_skolem_self_loop)) {
            let mut best = None;
            for (i, l) in lits.iter().enumerate() {
                if !l.positive {
                    let pc = partner_count(l);
                    let spec =
                        neg_lit_specificity(l, prec, sym_freqs, eq_like_preds, unary_rare_tier);
                    let not_var_eq_like = spec.0 > 0;
                    let score = (not_var_eq_like, Reverse(pc), spec);
                    if best.is_none_or(|(_, bs)| score > bs) {
                        best = Some((i, score));
                    }
                }
            }
            if let Some((idx, _)) = best {
                return vec![idx];
            }
        }
        return maximal_literals(kind, lits, prec);
    }

    if !matches!(
        sel_policy,
        LitSelection::Maximal | LitSelection::AllNegative
    ) && all_negs_dominated_with_extra_vars(kind, lits, prec, relaxed_dom, is_skolem, is_tier2)
    {
        return maximal_literals(kind, lits, prec);
    }

    match sel_policy {
        LitSelection::MaxNegative => {
            let mut best_neg: Option<(usize, (bool, usize))> = None;
            for (i, l) in lits.iter().enumerate() {
                if !l.positive {
                    let score = (!is_flex_ho_atom(&l.atom, prec), l.weight());
                    if best_neg.is_none_or(|(_, bs)| score > bs) {
                        best_neg = Some((i, score));
                    }
                }
            }
            if let Some((idx, _)) = best_neg {
                return vec![idx];
            }
            maximal_literals(kind, lits, prec)
        }
        LitSelection::BestNegEq => {
            let mut best = None;
            for (i, l) in lits.iter().enumerate() {
                if !l.positive {
                    let score =
                        neg_lit_specificity(l, prec, sym_freqs, eq_like_preds, unary_rare_tier);
                    if best.is_none_or(|(_, bs)| score > bs) {
                        best = Some((i, score));
                    }
                }
            }
            if let Some((idx, _)) = best {
                return vec![idx];
            }
            maximal_literals(kind, lits, prec)
        }
        LitSelection::Lookahead => {
            let mut best = None;
            for (i, l) in lits.iter().enumerate() {
                if !l.positive {
                    let pc = partner_count(l);
                    let spec =
                        neg_lit_specificity(l, prec, sym_freqs, eq_like_preds, unary_rare_tier);
                    let not_var_eq_like = spec.0 > 0;
                    let score = (not_var_eq_like, Reverse(pc), spec);
                    if best.is_none_or(|(_, bs)| score > bs) {
                        best = Some((i, score));
                    }
                }
            }
            if let Some((idx, _)) = best {
                return vec![idx];
            }
            maximal_literals(kind, lits, prec)
        }
        LitSelection::RareNeg => {
            let mut best = None;
            for (i, l) in lits.iter().enumerate() {
                if !l.positive {
                    let pc = partner_count(l);
                    let (tier, rev_vars, rev_freq, weight) =
                        neg_lit_specificity(l, prec, sym_freqs, eq_like_preds, unary_rare_tier);
                    let not_var_eq_like = tier > 0;
                    let score = (
                        not_var_eq_like,
                        Reverse(pc),
                        tier,
                        rev_freq,
                        rev_vars,
                        weight,
                    );
                    if best.is_none_or(|(_, bs)| score > bs) {
                        best = Some((i, score));
                    }
                }
            }
            if let Some((idx, _)) = best {
                return vec![idx];
            }
            maximal_literals(kind, lits, prec)
        }
        LitSelection::AllNegative => {
            let negs: Vec<usize> = lits
                .iter()
                .enumerate()
                .filter(|(_, l)| !l.positive)
                .map(|(i, _)| i)
                .collect();
            if !negs.is_empty() {
                let rigid_negs: Vec<usize> = if prec.ho_structural.is_empty() {
                    Vec::new()
                } else {
                    negs.iter()
                        .copied()
                        .filter(|&i| !is_flex_ho_atom(&lits[i].atom, prec))
                        .collect()
                };
                let pool = if !rigid_negs.is_empty() {
                    &rigid_negs
                } else {
                    &negs
                };
                if pool.len() <= 2 {
                    return pool.clone();
                }
                let best = *pool
                    .iter()
                    .max_by_key(|&&i| lits[i].weight())
                    .unwrap_or(&pool[0]);
                return vec![best];
            }
            maximal_literals(kind, lits, prec)
        }
        LitSelection::Maximal | LitSelection::MaximalNonSkolem => {
            maximal_literals(kind, lits, prec)
        }
    }
}

/// Compute all non-dominated (maximal) literals under the complete Bachmair–Ganzinger
/// multiset literal ordering (`+A ↦ {A}`, `¬A ↦ {A, A}`).
fn maximal_literals(kind: OrderingKind, lits: &[FoLit], prec: &SymPrecedence) -> Vec<usize> {
    let mut maximal = Vec::with_capacity(lits.len());
    for i in 0..lits.len() {
        let mut dominated = false;
        for j in 0..lits.len() {
            if i == j {
                continue;
            }
            if lit_strictly_greater(kind, &lits[j], &lits[i], prec) {
                dominated = true;
                break;
            }
        }
        if !dominated {
            maximal.push(i);
        }
    }
    if maximal.is_empty() {
        (0..lits.len()).collect()
    } else {
        maximal
    }
}

/// Complete Bachmair–Ganzinger multiset literal ordering:
/// `+P(t̄) ↦ {P(t̄)}`, `¬P(t̄) ↦ {P(t̄), P(t̄)}`,
/// `+(s = t) ↦ {s, t}`, `¬(s = t) ↦ {s, s, t, t}`.
pub(super) fn lit_strictly_greater(
    kind: OrderingKind,
    a: &FoLit,
    b: &FoLit,
    prec: &SymPrecedence,
) -> bool {
    if let (FoAtom::Eq(al, ar), FoAtom::Eq(bl, br)) = (&a.atom, &b.atom) {
        if a.positive != b.positive {
            if !a.positive {
                // `{al, al, ar, ar} ≻_mul {bl, br}` iff every element of `{bl, br}` is
                // equal to or strictly less than `al` or `ar`.
                let dom = |t: &FoTerm| -> bool {
                    al == t
                        || ar == t
                        || compare_terms(kind, al, t, prec) == TermCmp::Greater
                        || compare_terms(kind, ar, t, prec) == TermCmp::Greater
                };
                return dom(bl) && dom(br);
            }
            // `{al, ar} ≻_mul {bl, bl, br, br}`: a matching copy can cancel at most one of
            // `{bl, bl}`, leaving the other copy to be strictly dominated by the remaining side.
            let al_gt_bl = compare_terms(kind, al, bl, prec) == TermCmp::Greater;
            let al_gt_br = compare_terms(kind, al, br, prec) == TermCmp::Greater;
            let ar_gt_bl = compare_terms(kind, ar, bl, prec) == TermCmp::Greater;
            let ar_gt_br = compare_terms(kind, ar, br, prec) == TermCmp::Greater;
            return if al == bl || al == br {
                ar_gt_bl && ar_gt_br
            } else if ar == bl || ar == br {
                al_gt_bl && al_gt_br
            } else {
                (al_gt_bl || ar_gt_bl) && (al_gt_br || ar_gt_br)
            };
        }
    }
    if atom_strictly_greater(kind, &a.atom, &b.atom, prec) {
        return true;
    }
    if !a.positive && b.positive && atoms_equal_mod_symm(&a.atom, &b.atom) {
        return true;
    }
    false
}

fn atoms_equal_mod_symm(a: &FoAtom, b: &FoAtom) -> bool {
    match (a, b) {
        (FoAtom::Pred(p1, a1), FoAtom::Pred(p2, a2)) => p1 == p2 && a1 == a2,
        (FoAtom::Eq(l1, r1), FoAtom::Eq(l2, r2)) => {
            (l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2)
        }
        _ => false,
    }
}

/// Multiset extension over atom encodings: `Pred(p, args) ↦ {App(p, args)}`, `Eq(l, r) ↦ {l, r}`.
fn atom_strictly_greater(kind: OrderingKind, a: &FoAtom, b: &FoAtom, prec: &SymPrecedence) -> bool {
    match (a, b) {
        (FoAtom::Eq(al, ar), FoAtom::Eq(bl, br)) => {
            let al_gt_bl = compare_terms(kind, al, bl, prec) == TermCmp::Greater;
            let al_gt_br = compare_terms(kind, al, br, prec) == TermCmp::Greater;
            let ar_gt_bl = compare_terms(kind, ar, bl, prec) == TermCmp::Greater;
            let ar_gt_br = compare_terms(kind, ar, br, prec) == TermCmp::Greater;
            if al == bl {
                ar_gt_br
            } else if al == br {
                ar_gt_bl
            } else if ar == bl {
                al_gt_br
            } else if ar == br {
                al_gt_bl
            } else {
                (al_gt_bl || ar_gt_bl) && (al_gt_br || ar_gt_br)
            }
        }
        (FoAtom::Pred(pa, aa), FoAtom::Pred(pb, ab)) => match kind {
            OrderingKind::Kbo => compare_kbo_apps(*pa, aa, *pb, ab, prec) == TermCmp::Greater,
            OrderingKind::Lpo => Node::Predicate(*pa, aa).dominates(Node::Predicate(*pb, ab), prec),
        },
        (FoAtom::Pred(pa, aa), FoAtom::Eq(bl, br)) => match kind {
            OrderingKind::Kbo => {
                // Fast zero-clone check against both equality sides.
                let gt_side = |side: &FoTerm| -> bool {
                    let mut diffs = VarDiffs::new();
                    let ws = weight_and_vars_app(*pa, aa, prec, &mut diffs, 1);
                    let wt = weight_and_vars(side, prec, &mut diffs, -1);
                    let (all_nonneg, all_nonpos) = diffs.signs();
                    if all_nonneg && ws > wt {
                        return true;
                    }
                    if ws != wt || !all_nonneg || !all_nonpos {
                        return false;
                    }
                    matches!(side, FoTerm::App(g, _) if prec.rank(*pa) > prec.rank(*g))
                };
                gt_side(bl) && gt_side(br)
            }
            OrderingKind::Lpo => {
                let pred = Node::Predicate(*pa, aa);
                pred.dominates(Node::Term(bl), prec) && pred.dominates(Node::Term(br), prec)
            }
        },
        (FoAtom::Eq(al, ar), FoAtom::Pred(pb, ab)) => match kind {
            OrderingKind::Kbo => {
                let side_gt = |side: &FoTerm| -> bool {
                    let mut diffs = VarDiffs::new();
                    let ws = weight_and_vars(side, prec, &mut diffs, 1);
                    let wt = weight_and_vars_app(*pb, ab, prec, &mut diffs, -1);
                    let (all_nonneg, all_nonpos) = diffs.signs();
                    if all_nonneg && ws > wt {
                        return true;
                    }
                    if ws != wt || !all_nonneg || !all_nonpos {
                        return false;
                    }
                    matches!(side, FoTerm::App(f, _) if prec.rank(*f) > prec.rank(*pb))
                };
                side_gt(al) || side_gt(ar)
            }
            OrderingKind::Lpo => {
                let pred = Node::Predicate(*pb, ab);
                Node::Term(al).dominates(pred, prec) || Node::Term(ar).dominates(pred, prec)
            }
        },
    }
}

#[cfg(test)]
impl SymPrecedence {
    pub(super) fn test_uniform(n: usize) -> Self {
        Self {
            ranks: (0..n as u32).collect(),
            weights: vec![1usize; n],
            uniform_weights: true,
            split_preds: vec![false; n],
            ho_structural: Vec::new(),
            fool_const_count: 0,
        }
    }
}

#[cfg(test)]
mod multiset_tests {
    use super::*;

    #[test]
    fn lit_strictly_greater_is_transitive_across_same_and_opposite_polarity_equalities() {
        let prec = SymPrecedence::test_uniform(8);
        let x = FoTerm::Var(VarId(0));
        let z = FoTerm::Var(VarId(1));
        let fx = FoTerm::app(SymId(1), [x.clone()]);
        let hz = FoTerm::app(SymId(2), [z.clone()]);
        let ghz = FoTerm::app(SymId(3), [hz.clone()]);

        let a = FoLit {
            positive: true,
            atom: FoAtom::Eq(fx, ghz),
        };
        let b = FoLit {
            positive: false,
            atom: FoAtom::Eq(x.clone(), hz),
        };
        let c = FoLit {
            positive: true,
            atom: FoAtom::Eq(x, z),
        };
        for kind in [OrderingKind::Kbo, OrderingKind::Lpo] {
            assert!(
                lit_strictly_greater(kind, &a, &b, &prec),
                "a ≻ b must hold under {kind:?}"
            );
            assert!(
                lit_strictly_greater(kind, &b, &c, &prec),
                "b ≻ c must hold under {kind:?}"
            );
            assert!(
                lit_strictly_greater(kind, &a, &c, &prec),
                "transitivity a ≻ c must hold on disjoint same-polarity equalities under {kind:?}"
            );
        }
    }

    #[test]
    fn flex_ho_negative_literal_deprioritized_behind_rigid_neg_pred() {
        let mut prec = SymPrecedence::test_uniform(8);
        // SymId(1) = HoApp (structural), SymId(2) = sethood (rigid), SymId(3) = r2_hidden (rigid)
        prec.ho_structural = vec![false, true, false, false, false, false, false, false];
        let m = FoTerm::Var(VarId(0));
        let x = FoTerm::Var(VarId(1));
        let lits = vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(1), [m.clone(), x.clone()]),
            },
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(2), [m.clone()]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(SymId(3), [x, m]),
            },
        ];
        let freqs = vec![10u32; 8];
        let eq_like = vec![false; 8];
        let unary_tiers = vec![4u8; 8];
        let skolem = vec![false; 8];
        for policy in [
            LitSelection::BestNegEq,
            LitSelection::Lookahead,
            LitSelection::MaxNegative,
            LitSelection::AllNegative,
        ] {
            let sel = select_literals(
                OrderingKind::Kbo,
                policy,
                &lits,
                &prec,
                &freqs,
                &eq_like,
                &unary_tiers,
                0,
                &skolem,
                true,
                |_| 1,
            );
            assert_eq!(
                sel,
                vec![1],
                "policy {policy:?} must select rigid ¬sethood(M) over flex ¬HoApp(M, X)"
            );
        }
    }

    #[test]
    fn unary_bare_var_guard_deprioritized_below_multi_arg_compound_and_nonvar_diseq() {
        let prec = SymPrecedence::test_uniform(16);
        let x = FoTerm::Var(VarId(0));
        let y = FoTerm::Var(VarId(1));
        let a = FoTerm::constant(SymId(5));
        let fx = FoTerm::app(SymId(6), [x.clone()]);
        let mut freqs = vec![2u32; 16];
        freqs[1] = 24; // high-frequency unary typing guard `g(X)`
        freqs[2] = 24; // high-frequency binary relation `R(X, Y)`
        let eq_like = vec![false; 16];
        let unary_tiers = vec![4u8; 16];
        let skolem = vec![false; 16];

        // 1. `¬g(X)` vs `¬R(X, Y)` -> must select `¬R(X, Y)` (multi-arg, tier 4 > tier 1).
        let lits_multi = vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(1), [x.clone()]),
            },
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(2), [x.clone(), y.clone()]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(SymId(3), [x.clone(), y.clone()]),
            },
        ];
        for policy in [LitSelection::BestNegEq, LitSelection::Lookahead] {
            let sel = select_literals(
                OrderingKind::Kbo,
                policy,
                &lits_multi,
                &prec,
                &freqs,
                &eq_like,
                &unary_tiers,
                0,
                &skolem,
                true,
                |_| 10,
            );
            assert_eq!(sel, vec![1], "{policy:?} must prefer multi-arg ¬R(X,Y) over ¬g(X)");
        }

        // 2. `¬g(X)` vs `¬g(f(X))` -> must select compound `¬g(f(X))` (tier 5 > tier 1).
        let lits_comp = vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(1), [x.clone()]),
            },
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(1), [fx.clone()]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(SymId(3), [x.clone()]),
            },
        ];
        let sel_comp = select_literals(
            OrderingKind::Kbo,
            LitSelection::BestNegEq,
            &lits_comp,
            &prec,
            &freqs,
            &eq_like,
            &unary_tiers,
            0,
            &skolem,
            true,
            |_| 10,
        );
        assert_eq!(sel_comp, vec![1], "BestNegEq must prefer compound ¬g(f(X)) over ¬g(X)");

        // 3. `¬g(X)` vs non-var disequality `f(X) != a` -> must select `f(X) != a` (tier 3 > tier 1).
        let lits_diseq = vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(1), [x.clone()]),
            },
            FoLit {
                positive: false,
                atom: FoAtom::Eq(fx, a),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(SymId(3), [x.clone()]),
            },
        ];
        let sel_diseq = select_literals(
            OrderingKind::Kbo,
            LitSelection::BestNegEq,
            &lits_diseq,
            &prec,
            &freqs,
            &eq_like,
            &unary_tiers,
            0,
            &skolem,
            true,
            |_| 10,
        );
        assert_eq!(
            sel_diseq,
            vec![1],
            "BestNegEq must prefer non-var disequality f(X)!=a over high-freq unary guard ¬g(X)"
        );

        // 4. Low-frequency modus ponens (`f = 4 < 8`, LCL004 `rule_2`):
        //    `theorem(X) | ~theorem(implies(Y, X)) | ~theorem(Y)` must select compound
        //    `~theorem(implies(Y, X))` (tier 5) over bare-var `~theorem(Y)` (tier 4)!
        let mut low_freqs = vec![4u32; 16];
        low_freqs[7] = 4; // `theorem` with frequency 4 < 8
        let imp_yx = FoTerm::app(SymId(8), [y.clone(), x.clone()]);
        let lits_mp = vec![
            FoLit {
                positive: true,
                atom: FoAtom::pred(SymId(7), [x]),
            },
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(7), [imp_yx]),
            },
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(7), [y]),
            },
        ];
        for policy in [LitSelection::BestNegEq, LitSelection::Lookahead] {
            let sel_mp = select_literals(
                OrderingKind::Kbo,
                policy,
                &lits_mp,
                &prec,
                &low_freqs,
                &eq_like,
                &unary_tiers,
                0,
                &skolem,
                true,
                |_| 10,
            );
            assert_eq!(
                sel_mp,
                vec![1],
                "{policy:?} must select compound ~theorem(implies(Y,X)) over bare ~theorem(Y) even at low freq"
            );
        }

        // 5. Structural sort-guard separation (R43B):
        //    - Rare (`f = 3 < 8`) non-guard domain unary `¬P_rare(X)` sits at tier 4 (beating
        //      high-freq `¬g(X)` [tier 1], non-var disequality [tier 3], and 2-var `¬in(X,A)` [tier 4, 2 vars]).
        //    - Structural sort guard `¬g_s1(X)` (`sort_guard_preds[9] = true`, even with `f = 3 < 8`!)
        //      sits at tier 1 (strictly below non-var disequality `f(X) != a` [tier 3] and `¬R(X, Y)` [tier 4]).
        let mut mixed_freqs = vec![24u32; 16];
        mixed_freqs[9] = 3; // rare unary predicate
        let lits_rare_vs_freq_unary = vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(2), [FoTerm::Var(VarId(0))]),
            },
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(9), [FoTerm::Var(VarId(0))]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(SymId(3), [FoTerm::Var(VarId(0))]),
            },
        ];
        for policy in [LitSelection::BestNegEq, LitSelection::Lookahead] {
            let sel = select_literals(
                OrderingKind::Kbo,
                policy,
                &lits_rare_vs_freq_unary,
                &prec,
                &mixed_freqs,
                &eq_like,
                &unary_tiers,
                0,
                &skolem,
                true,
                |_| 10,
            );
            assert_eq!(
                sel,
                vec![1],
                "{policy:?} must prefer rare domain unary ¬P_rare(X) (tier 4) over high-freq unary ¬g(X) (tier 1)"
            );
        }

        let lits_rare_vs_diseq = vec![
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(9), [FoTerm::Var(VarId(0))]),
            },
            FoLit {
                positive: false,
                atom: FoAtom::Eq(
                    FoTerm::app(SymId(5), [FoTerm::Var(VarId(0))]),
                    FoTerm::constant(SymId(6)),
                ),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(SymId(3), [FoTerm::Var(VarId(0))]),
            },
        ];
        let lits_bin_vs_diseq = vec![
            FoLit {
                positive: false,
                atom: FoAtom::Eq(
                    FoTerm::app(SymId(5), [FoTerm::Var(VarId(0))]),
                    FoTerm::constant(SymId(6)),
                ),
            },
            FoLit {
                positive: false,
                atom: FoAtom::pred(SymId(2), [FoTerm::Var(VarId(0)), FoTerm::Var(VarId(1))]),
            },
            FoLit {
                positive: true,
                atom: FoAtom::pred(SymId(3), [FoTerm::Var(VarId(0))]),
            },
        ];
        let mut bin_freqs = vec![4u32; 16];
        bin_freqs[9] = 3;
        let mut guard_9 = vec![4u8; 16];
        guard_9[9] = 1;
        let mut non_horn_9 = vec![4u8; 16];
        non_horn_9[9] = 2;
        for policy in [LitSelection::BestNegEq, LitSelection::Lookahead] {
            let sel_guard = select_literals(
                OrderingKind::Kbo,
                policy,
                &lits_rare_vs_diseq,
                &prec,
                &mixed_freqs,
                &eq_like,
                &guard_9,
                0,
                &skolem,
                true,
                |_| 10,
            );
            assert_eq!(
                sel_guard,
                vec![1],
                "{policy:?} must prefer non-var disequality f(X)!=a (tier 3) over structural sort guard ¬g_s1(X) (tier 1)"
            );
            let sel_non_horn = select_literals(
                OrderingKind::Kbo,
                policy,
                &lits_rare_vs_diseq,
                &prec,
                &mixed_freqs,
                &eq_like,
                &non_horn_9,
                0,
                &skolem,
                true,
                |_| 10,
            );
            assert_eq!(
                sel_non_horn,
                vec![1],
                "{policy:?} must prefer non-var disequality f(X)!=a (tier 3) over non-Horn rare unary (tier 2)"
            );
            let sel_domain = select_literals(
                OrderingKind::Kbo,
                policy,
                &lits_rare_vs_diseq,
                &prec,
                &mixed_freqs,
                &eq_like,
                &unary_tiers,
                0,
                &skolem,
                true,
                |_| 10,
            );
            assert_eq!(
                sel_domain,
                vec![0],
                "{policy:?} must prefer rare pure-Horn domain unary ¬P_rare(X) (tier 4) over non-var disequality f(X)!=a (tier 3)"
            );
            let sel_bin = select_literals(
                OrderingKind::Kbo,
                policy,
                &lits_bin_vs_diseq,
                &prec,
                &bin_freqs,
                &eq_like,
                &unary_tiers,
                0,
                &skolem,
                true,
                |_| 10,
            );
            assert_eq!(
                sel_bin,
                vec![1],
                "{policy:?} must prefer multi-arg bare-var ¬R(X,Y) (tier 4) over non-var disequality f(X)!=a (tier 3)"
            );
        }

        // 6. `SymPrecedenceKind::UnaryFirst` ranks unary symbols above binary and constants,
        //    and lower-frequency unary above higher-frequency unary.
        use super::super::term::SymTable;
        use felix_core::CanonicalTerm;
        let mut uf_table: SymTable<u32> = SymTable::new();
        let c0 = uf_table.intern(CanonicalTerm::Global(100), 0);
        let u_hi = uf_table.intern(CanonicalTerm::Global(101), 1);
        let u_lo = uf_table.intern(CanonicalTerm::Global(102), 1);
        let b2 = uf_table.intern(CanonicalTerm::Global(103), 2);
        let uf_meta = uf_table.snapshot_meta();
        let mut uf_freqs = vec![1u32; uf_meta.len()];
        uf_freqs[u_hi.0 as usize] = 20;
        uf_freqs[u_lo.0 as usize] = 2;
        uf_freqs[b2.0 as usize] = 1;
        uf_freqs[c0.0 as usize] = 1;
        let uf_prec = SymPrecedence::by_kind(
            SymPrecedenceKind::UnaryFirst,
            &uf_meta,
            &uf_freqs,
            &vec![false; uf_meta.len()],
            &[],
            true,
            false,
            false,
        );
        assert!(uf_prec.rank(u_lo) > uf_prec.rank(u_hi), "rarer unary outranks frequent unary");
        assert!(uf_prec.rank(u_hi) > uf_prec.rank(b2), "unary outranks binary in UnaryFirst");
        assert!(uf_prec.rank(b2) > uf_prec.rank(c0), "binary outranks constant in UnaryFirst");
    }
}
