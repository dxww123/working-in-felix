//! Custom high-performance arena-indexed Earley parser with Aycock-Horspool
//! nullable handling and SPPF (Shared Packed Parse Forest) ambiguity extraction.
//!
//! Designed as a faithful, GC-free replacement for Haskell's `Earley 0.13.0.1`
//! used by `Felix.Syntax.Earley` and `Felix.Syntax.Concrete`:
//! - Supports arbitrary CFGs (left recursion, right recursion, mutual recursion,
//!   epsilon/nullable productions, and ambiguous grammars).
//! - Precomputes token-independent nullable sets once per compiled grammar and
//!   reuses them across independent token chunks (`CompiledGrammar`).
//! - Enumerates all full parses in deterministic grammar order, plus produces
//!   an `EarleyReport` with farthest position and expected terminal labels.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Arc;

use crate::limits::{
    Budget, ResourceLimit, BACKPOINTERS, BLOCK_TOKENS, CHART_ITEMS, GRAMMAR_SIZE, PARSE_WORK,
};

/// Zero-dependency fast deterministic FxHasher for internal Earley integer-tuple
/// tables (`R16-G7-P2-1`), avoiding cryptographic SipHash-1-3 overhead on hot loops.
#[derive(Default)]
struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ (b as u64)).wrapping_mul(0x517cc1b727220a95);
        }
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
}

type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
type FxHashSet<K> = HashSet<K, BuildHasherDefault<FxHasher>>;

/// Dense identifier for a grammar nonterminal.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NonTerminal(pub u32);

/// Predicate matching a single input token.
pub type TerminalMatcher<T> = Arc<dyn Fn(&T) -> bool + Send + Sync>;

/// One symbol in a production right-hand side.
#[derive(Clone)]
pub enum Symbol<T> {
    NonTerminal(NonTerminal),
    Terminal {
        label: Arc<str>,
        matcher: TerminalMatcher<T>,
        /// Optional deterministic key for O(1) first-terminal lookup during Earley
        /// prediction (`R13-G7-P2-2`). `matcher(tok)` is still checked on hit so hash
        /// collisions remain 100% lossless and sound.
        exact_key: Option<u64>,
    },
}

impl<T> fmt::Debug for Symbol<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Symbol::NonTerminal(nt) => write!(f, "NT({})", nt.0),
            Symbol::Terminal { label, .. } => write!(f, "T({label})"),
        }
    }
}

/// Semantic value passed between productions.
/// Using `Arc<V>` keeps forest extraction O(1) when sharing sub-derivations.
pub type ActionFn<T, V> = Arc<dyn Fn(&[ChildValue<T, V>]) -> V + Send + Sync>;

#[derive(Clone, Debug)]
pub enum ChildValue<T, V> {
    Token(T),
    Value(Arc<V>),
}

impl<T, V> ChildValue<T, V> {
    pub fn as_token(&self) -> &T {
        match self {
            ChildValue::Token(t) => t,
            ChildValue::Value(_) => panic!("expected token child"),
        }
    }

    pub fn as_value(&self) -> &V {
        match self {
            ChildValue::Value(v) => v,
            ChildValue::Token(_) => panic!("expected value child"),
        }
    }
}

/// Optional predicate-guarded semantic action returning `None` to discard a parse
/// branch (e.g., math-mode whitespace adjacency in `annotationWordPos`, `R13-G6-B14`).
pub type GuardedActionFn<T, V> = Arc<dyn Fn(&[ChildValue<T, V>]) -> Option<V> + Send + Sync>;

#[derive(Clone)]
enum ProdAction<T, V> {
    Fn(ActionFn<T, V>),
    GuardedFn(GuardedActionFn<T, V>),
    /// Zero-clone pass-through returning `Arc::clone` of child `usize` (`R13-G7-P2-3`).
    PassThrough(usize),
}

#[derive(Clone)]
struct Production<T, V> {
    lhs: NonTerminal,
    rhs: Vec<Symbol<T>>,
    action: ProdAction<T, V>,
}

/// Builder for a mutually-recursive Earley grammar.
#[derive(Clone)]
pub struct GrammarBuilder<T, V> {
    num_nonterminals: u32,
    names: Vec<String>,
    productions: Vec<Production<T, V>>,
    rules_by_lhs: Vec<Vec<usize>>,
}

impl<T, V> fmt::Debug for GrammarBuilder<T, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GrammarBuilder")
            .field("num_nonterminals", &self.num_nonterminals)
            .field("num_productions", &self.productions.len())
            .finish()
    }
}

impl<T, V> Default for GrammarBuilder<T, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, V> GrammarBuilder<T, V> {
    pub fn new() -> Self {
        Self {
            num_nonterminals: 0,
            names: Vec::new(),
            productions: Vec::new(),
            rules_by_lhs: Vec::new(),
        }
    }

    pub fn new_nonterminal(&mut self, name: impl Into<String>) -> NonTerminal {
        let id = NonTerminal(self.num_nonterminals);
        self.num_nonterminals += 1;
        self.names.push(name.into());
        self.rules_by_lhs.push(Vec::new());
        id
    }

    pub fn add_production<F>(&mut self, lhs: NonTerminal, rhs: Vec<Symbol<T>>, action: F)
    where
        F: Fn(&[ChildValue<T, V>]) -> V + Send + Sync + 'static,
    {
        let prod_idx = self.productions.len();
        self.productions.push(Production {
            lhs,
            rhs,
            action: ProdAction::Fn(Arc::new(action)),
        });
        self.rules_by_lhs[lhs.0 as usize].push(prod_idx);
    }

    /// Add a production whose semantic action may return `None` to reject an
    /// ill-spaced match during forest extraction (`R13-G6-B14`).
    pub fn add_guarded_production<F>(&mut self, lhs: NonTerminal, rhs: Vec<Symbol<T>>, action: F)
    where
        F: Fn(&[ChildValue<T, V>]) -> Option<V> + Send + Sync + 'static,
    {
        let prod_idx = self.productions.len();
        self.productions.push(Production {
            lhs,
            rhs,
            action: ProdAction::GuardedFn(Arc::new(action)),
        });
        self.rules_by_lhs[lhs.0 as usize].push(prod_idx);
    }

    /// Add a production whose semantic value is `Arc::clone` of the nonterminal child at
    /// `child_idx`, avoiding deep AST cloning across precedence chains (`R13-G7-P2-3`).
    pub fn add_passthrough(&mut self, lhs: NonTerminal, rhs: Vec<Symbol<T>>, child_idx: usize) {
        debug_assert!(matches!(rhs.get(child_idx), Some(Symbol::NonTerminal(_))));
        let prod_idx = self.productions.len();
        self.productions.push(Production {
            lhs,
            rhs,
            action: ProdAction::PassThrough(child_idx),
        });
        self.rules_by_lhs[lhs.0 as usize].push(prod_idx);
    }

    pub fn terminal<F>(label: impl Into<Arc<str>>, matcher: F) -> Symbol<T>
    where
        F: Fn(&T) -> bool + Send + Sync + 'static,
    {
        Symbol::Terminal {
            label: label.into(),
            matcher: Arc::new(matcher),
            exact_key: None,
        }
    }

    /// Terminal with an exact lookup key for O(1) prediction indexing (`R13-G7-P2-2`).
    pub fn terminal_exact<F>(label: impl Into<Arc<str>>, key: u64, matcher: F) -> Symbol<T>
    where
        F: Fn(&T) -> bool + Send + Sync + 'static,
    {
        Symbol::Terminal {
            label: label.into(),
            matcher: Arc::new(matcher),
            exact_key: Some(key),
        }
    }

    /// Charge the actual grammar, including all generated productions, before
    /// nullable analysis and construction of the token prediction indexes.
    pub(crate) fn charge_grammar(&self, builds: &mut Budget) -> Result<(), ResourceLimit> {
        let mut size = GRAMMAR_SIZE.budget();
        size.consume(self.names.len())?;
        for prod in &self.productions {
            size.consume(1 + prod.rhs.len())?;
        }
        builds.consume(GRAMMAR_SIZE.limit - size.remaining())
    }

    pub fn compile(self, start: NonTerminal) -> CompiledGrammar<T, V> {
        let n = self.num_nonterminals as usize;
        assert!(
            (start.0 as usize) < n,
            "start nonterminal {:?} out of bounds (num_nonterminals={n})",
            start
        );
        let mut nullable = vec![false; n];
        // Fixed-point computation of nullable nonterminals.
        let mut changed = true;
        while changed {
            changed = false;
            for prod in &self.productions {
                let lhs = prod.lhs.0 as usize;
                if nullable[lhs] {
                    continue;
                }
                let all_nullable = prod.rhs.iter().all(|sym| match sym {
                    Symbol::NonTerminal(nt) => nullable[nt.0 as usize],
                    Symbol::Terminal { .. } => false,
                });
                if all_nullable {
                    nullable[lhs] = true;
                    changed = true;
                }
            }
        }
        let mut keyed_first: Vec<FxHashMap<u64, Vec<usize>>> = vec![FxHashMap::default(); n];
        let mut unkeyed_first: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (nt_idx, prods) in self.rules_by_lhs.iter().enumerate() {
            for &prod_idx in prods {
                match self.productions[prod_idx].rhs.first() {
                    Some(Symbol::Terminal {
                        exact_key: Some(k), ..
                    }) => {
                        keyed_first[nt_idx].entry(*k).or_default().push(prod_idx);
                    }
                    _ => {
                        unkeyed_first[nt_idx].push(prod_idx);
                    }
                }
            }
        }
        CompiledGrammar {
            start,
            names: self.names,
            productions: self.productions,
            rules_by_lhs: self.rules_by_lhs,
            keyed_first,
            unkeyed_first,
            nullable,
        }
    }
}

/// Reusable compiled Earley grammar with precomputed nullable table and
/// O(1) first-terminal lookup index (`R13-G7-P2-2`).
pub struct CompiledGrammar<T, V> {
    start: NonTerminal,
    names: Vec<String>,
    productions: Vec<Production<T, V>>,
    rules_by_lhs: Vec<Vec<usize>>,
    keyed_first: Vec<FxHashMap<u64, Vec<usize>>>,
    unkeyed_first: Vec<Vec<usize>>,
    nullable: Vec<bool>,
}

impl<T, V> fmt::Debug for CompiledGrammar<T, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompiledGrammar")
            .field("start", &self.start)
            .field("nonterminals", &self.names.len())
            .field("productions", &self.productions.len())
            .finish()
    }
}

/// Parse diagnostic report mirroring `Text.Earley.Report`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EarleyReport<T> {
    pub position: usize,
    pub expected: Vec<String>,
    pub unconsumed: Vec<T>,
    /// If set, parsing stopped without returning any partial values. No input
    /// is cloned into the diagnostic on resource exhaustion.
    pub resource_limit: Option<ResourceLimit>,
}

/// Earley chart item: `(prod_idx, dot, origin)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct EarleyItem {
    prod: usize,
    dot: usize,
    origin: usize,
}

/// Completed nonterminal span key `(nt, start, end)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct SpanKey {
    nt: NonTerminal,
    start: usize,
    end: usize,
}

/// Key for partial item forest tracking: `(prod, dot, origin, end)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct PartialKey {
    prod: usize,
    dot: usize,
    origin: usize,
    end: usize,
}

/// The only write path for chart items, waiter indexes and packed splits.
/// A completed production is a distinct chart item, so its storage is already
/// covered by the item budget. Multiple splits may reach the same item.
struct Chart<'a, T, V> {
    productions: &'a [Production<T, V>],
    columns: Vec<Vec<EarleyItem>>,
    waiters: Vec<FxHashMap<NonTerminal, Vec<EarleyItem>>>,
    backpointers: FxHashMap<PartialKey, Vec<usize>>,
    backpointer_sets: FxHashMap<PartialKey, FxHashSet<usize>>,
    items: Budget,
    splits: Budget,
}

impl<'a, T, V> Chart<'a, T, V> {
    fn new(productions: &'a [Production<T, V>], len: usize) -> Result<Self, ResourceLimit> {
        BLOCK_TOKENS.check(len)?;
        Ok(Self {
            productions,
            columns: vec![Vec::new(); len + 1],
            waiters: vec![FxHashMap::default(); len + 1],
            backpointers: FxHashMap::default(),
            backpointer_sets: FxHashMap::default(),
            items: CHART_ITEMS.budget(),
            splits: BACKPOINTERS.budget(),
        })
    }

    fn insert(
        &mut self,
        col: usize,
        item: EarleyItem,
        seen: &mut FxHashSet<EarleyItem>,
    ) -> Result<(), ResourceLimit> {
        if seen.insert(item) {
            self.items.consume(1)?;
            if let Some(Symbol::NonTerminal(nt)) = self.productions[item.prod].rhs.get(item.dot) {
                self.waiters[col].entry(*nt).or_default().push(item);
            }
            self.columns[col].push(item);
        }
        Ok(())
    }

    /// Advance one symbol spanning [mid, end]. Keep all distinct splits even
    /// when the resulting chart item was already inserted by a different path.
    fn advance(
        &mut self,
        mut item: EarleyItem,
        mid: usize,
        end: usize,
        seen: &mut FxHashSet<EarleyItem>,
    ) -> Result<(), ResourceLimit> {
        item.dot += 1;
        let key = PartialKey {
            prod: item.prod,
            dot: item.dot,
            origin: item.origin,
            end,
        };
        let list = self.backpointers.entry(key).or_default();
        // Most keys need only one or two splits. Promote wide lists to a hash
        // set for deduplication without changing the order used for extraction.
        let fresh = match self.backpointer_sets.get_mut(&key) {
            Some(set) => set.insert(mid),
            None => !list.contains(&mid),
        };
        if fresh {
            self.splits.consume(1)?;
            list.push(mid);
            if list.len() == 16 {
                self.backpointer_sets
                    .insert(key, list.iter().copied().collect());
            }
        }
        self.insert(end, item, seen)
    }

    /// Return whether terminal lookahead was applied, for the diagnostic at 0.
    fn predict(
        &mut self,
        prod: usize,
        pos: usize,
        tokens: &[T],
        current: &mut FxHashSet<EarleyItem>,
        next: &mut FxHashSet<EarleyItem>,
    ) -> Result<bool, ResourceLimit> {
        let item = EarleyItem {
            prod,
            dot: 0,
            origin: pos,
        };
        if let Some(Symbol::Terminal { matcher, .. }) = self.productions[prod].rhs.first() {
            if tokens.get(pos).is_some_and(|t| matcher(t)) {
                self.advance(item, pos, pos + 1, next)?;
            }
            Ok(true)
        } else {
            self.insert(pos, item, current)?;
            Ok(false)
        }
    }

    fn finish(
        mut self,
        farthest_pos: usize,
    ) -> (Vec<EarleyItem>, FxHashMap<PartialKey, Vec<usize>>) {
        (
            std::mem::take(&mut self.columns[farthest_pos]),
            self.backpointers,
        )
    }
}

struct MemoEntry<V> {
    values: Vec<Arc<V>>,
    /// True iff ALL distinct acyclic derivations of this span were extracted.
    complete: bool,
    /// The extraction cap with which `values` was computed.
    limit_used: usize,
}

struct ExtractCtx<'a, T, V> {
    tokens: &'a [T],
    completed_prods: &'a FxHashMap<SpanKey, Vec<usize>>,
    backpointers: &'a FxHashMap<PartialKey, Vec<usize>>,
    memo: FxHashMap<SpanKey, MemoEntry<V>>,
    visiting: FxHashSet<SpanKey>,
}

enum ChildSlot<T, V> {
    Token(T),
    Values(Vec<Arc<V>>),
}

enum FramePhase<T, V> {
    NextProd,
    NextSplit,
    ResolveChild {
        resolve_idx: usize,
        slots: Vec<ChildSlot<T, V>>,
    },
}

struct SpanFrame<T, V> {
    span: SpanKey,
    req_limit: usize,
    child_limit: usize,
    prods: Vec<usize>,
    prod_pos: usize,
    cur_prod: usize,
    splits: Vec<usize>,
    split_stack: Vec<(usize, usize)>,
    nullary_pending: bool,
    phase: FramePhase<T, V>,
    out: Vec<Arc<V>>,
    hit_cycle: bool,
    saw_incomplete_child: bool,
    stopped_early: bool,
}

#[inline(never)]
fn invoke_action<T, V>(action: &ProdAction<T, V>, children: &[ChildValue<T, V>]) -> Option<Arc<V>> {
    match action {
        ProdAction::Fn(f) => Some(Arc::new((f)(children))),
        ProdAction::GuardedFn(f) => (f)(children).map(Arc::new),
        ProdAction::PassThrough(idx) => match &children[*idx] {
            ChildValue::Value(v) => Some(Arc::clone(v)),
            ChildValue::Token(_) => panic!("expected value child in passthrough production"),
        },
    }
}

impl<T: Clone, V> CompiledGrammar<T, V> {
    pub fn is_nullable(&self, nt: NonTerminal) -> bool {
        self.nullable[nt.0 as usize]
    }
}

impl<T: Clone, V: PartialEq> CompiledGrammar<T, V> {
    /// Run a full Earley parse over `tokens`, returning distinct complete parse
    /// results plus an `EarleyReport`.
    ///
    /// `max_results` caps the number of **distinct** values extracted per span
    /// (use `usize::MAX` for no result cap). Resource limits still apply and
    /// are reported in `EarleyReport::resource_limit`. Deduplication precedes
    /// `max_results` so redundant derivations of identical ASTs cannot hide
    /// genuine ambiguity.
    pub fn full_parses(&self, tokens: &[T], max_results: usize) -> (Vec<Arc<V>>, EarleyReport<T>) {
        self.full_parses_impl(tokens, None, max_results, &mut PARSE_WORK.budget())
    }

    /// Run a full Earley parse using precomputed per-token keys matching
    /// `GrammarBuilder::terminal_exact` (`R13-G7-P2-2`). `token_keys.len()` MUST
    /// equal `tokens.len()`.
    pub fn full_parses_with_keys(
        &self,
        tokens: &[T],
        token_keys: &[u64],
        max_results: usize,
    ) -> (Vec<Arc<V>>, EarleyReport<T>) {
        debug_assert_eq!(tokens.len(), token_keys.len());
        let keys = if token_keys.len() == tokens.len() {
            Some(token_keys)
        } else {
            None
        };
        self.full_parses_impl(tokens, keys, max_results, &mut PARSE_WORK.budget())
    }

    fn full_parses_impl(
        &self,
        tokens: &[T],
        token_keys: Option<&[u64]>,
        max_results: usize,
        work: &mut Budget,
    ) -> (Vec<Arc<V>>, EarleyReport<T>) {
        self.try_full_parses(tokens, token_keys, max_results, work)
            .unwrap_or_else(|limit| {
                (
                    Vec::new(),
                    EarleyReport {
                        position: 0,
                        expected: Vec::new(),
                        unconsumed: Vec::new(),
                        resource_limit: Some(limit),
                    },
                )
            })
    }

    pub(crate) fn try_full_parses(
        &self,
        tokens: &[T],
        token_keys: Option<&[u64]>,
        max_results: usize,
        work: &mut Budget,
    ) -> Result<(Vec<Arc<V>>, EarleyReport<T>), ResourceLimit> {
        self.try_full_parses_observed(tokens, token_keys, max_results, work, &mut None)
    }

    pub(crate) fn try_full_parses_observed(
        &self,
        tokens: &[T],
        token_keys: Option<&[u64]>,
        max_results: usize,
        work: &mut Budget,
        ambiguity: &mut Option<std::ops::Range<usize>>,
    ) -> Result<(Vec<Arc<V>>, EarleyReport<T>), ResourceLimit> {
        *ambiguity = None;
        let len = tokens.len();
        let productions = &self.productions;
        let mut chart = Chart::new(productions, len)?;
        work.consume(len + 1)?;
        // Rolling dedup sets for just the current and next columns.
        let mut cur_set = FxHashSet::default();
        let mut next_set = FxHashSet::default();
        let mut completed_prods: FxHashMap<SpanKey, Vec<usize>> = FxHashMap::default();

        let mut start_predicted_filtered = false;
        for &prod_idx in &self.rules_by_lhs[self.start.0 as usize] {
            work.consume(1)?;
            start_predicted_filtered |=
                chart.predict(prod_idx, 0, tokens, &mut cur_set, &mut next_set)?;
        }

        let mut farthest_pos = 0usize;
        let mut predicted_at_pos = vec![usize::MAX; self.rules_by_lhs.len()];
        let mut predicted_at_farthest: Vec<NonTerminal> = Vec::new();
        let mut cur_predicted_nts: Vec<NonTerminal> = Vec::new();
        let mut waiter_buf: Vec<EarleyItem> = Vec::new();
        let mut completed_at_pos: FxHashSet<(NonTerminal, usize)> = FxHashSet::default();
        if start_predicted_filtered {
            predicted_at_farthest.push(self.start);
        }

        for pos in 0..=len {
            let col_nonempty = !chart.columns[pos].is_empty();
            if col_nonempty {
                farthest_pos = pos;
                cur_predicted_nts.clear();
                if pos == 0 && start_predicted_filtered {
                    cur_predicted_nts.push(self.start);
                }
            }
            completed_at_pos.clear();
            let mut idx = 0usize;
            while idx < chart.columns[pos].len() {
                work.consume(1)?;
                let item = chart.columns[pos][idx];
                idx += 1;

                let prod = &productions[item.prod];
                if item.dot < prod.rhs.len() {
                    match &prod.rhs[item.dot] {
                        Symbol::NonTerminal(nt) => {
                            let nt = *nt;
                            // Predict all productions of `nt` at `pos` at most once, with
                            // lossless 1-token terminal lookahead (never inserting non-matching
                            // terminal-headed lexicon productions into `chart.columns[pos]`, `R12-G7-5`).
                            if predicted_at_pos[nt.0 as usize] != pos {
                                predicted_at_pos[nt.0 as usize] = pos;
                                cur_predicted_nts.push(nt);
                                let nt_idx = nt.0 as usize;
                                let mut try_predict_prod =
                                    |next_prod| -> Result<(), ResourceLimit> {
                                        work.consume(1)?;
                                        chart.predict(
                                            next_prod,
                                            pos,
                                            tokens,
                                            &mut cur_set,
                                            &mut next_set,
                                        )?;
                                        Ok(())
                                    };
                                if let Some(keys) = token_keys {
                                    if let Some(&k) = keys.get(pos) {
                                        if let Some(bucket) = self.keyed_first[nt_idx].get(&k) {
                                            for &next_prod in bucket {
                                                try_predict_prod(next_prod)?;
                                            }
                                        }
                                    }
                                    for &next_prod in &self.unkeyed_first[nt_idx] {
                                        try_predict_prod(next_prod)?;
                                    }
                                } else {
                                    for &next_prod in &self.rules_by_lhs[nt_idx] {
                                        try_predict_prod(next_prod)?;
                                    }
                                }
                            }
                            // Aycock-Horspool: if `nt` is nullable (or already completed
                            // from `pos` to `pos`), advance immediately!
                            if self.nullable[nt.0 as usize] || completed_at_pos.contains(&(nt, pos))
                            {
                                chart.advance(item, pos, pos, &mut cur_set)?;
                            }
                        }
                        Symbol::Terminal {
                            matcher, exact_key, ..
                        } => {
                            if pos < len
                                && exact_key
                                    .zip(token_keys)
                                    .is_none_or(|(ek, keys)| keys[pos] == ek)
                                && matcher(&tokens[pos])
                            {
                                chart.advance(item, pos, pos + 1, &mut next_set)?;
                            }
                        }
                    }
                } else {
                    // Complete: `prod.lhs` finished over `[item.origin, pos]`.
                    let lhs = prod.lhs;
                    let span = SpanKey {
                        nt: lhs,
                        start: item.origin,
                        end: pos,
                    };
                    // Each (production, origin, end) can complete only once:
                    // the final dot is fixed and the chart already deduplicated it.
                    completed_prods.entry(span).or_default().push(item.prod);
                    completed_at_pos.insert((lhs, item.origin));

                    // Advance ONLY items in `chart[item.origin]` waiting on `lhs` (`R12-G7-5`).
                    // Copy the waiter slice once into `waiter_buf` to avoid re-hashing `lhs`
                    // on every waiter iteration (`R13-G7-P2-2`).
                    waiter_buf.clear();
                    if let Some(ws) = chart.waiters[item.origin].get(&lhs) {
                        // Pay for every completion attempt, including duplicates.
                        work.consume(ws.len())?;
                        waiter_buf.extend_from_slice(ws);
                    }
                    for &waiting in &waiter_buf {
                        chart.advance(waiting, item.origin, pos, &mut cur_set)?;
                    }
                }
            }
            if col_nonempty {
                std::mem::swap(&mut predicted_at_farthest, &mut cur_predicted_nts);
            }
            std::mem::swap(&mut cur_set, &mut next_set);
            next_set.clear();
        }

        // Release the chart and waiter indexes before materializing semantic values.
        let (farthest_items, backpointers) = chart.finish(farthest_pos);
        // Extract distinct complete derivations first; only allocate `EarleyReport::expected`
        // strings on parse failure (or `max_results == 0`) (`R12-G7-5`).
        let values = if max_results == 0 {
            Vec::new()
        } else {
            let root_span = SpanKey {
                nt: self.start,
                start: 0,
                end: len,
            };
            let mut ctx = ExtractCtx {
                tokens,
                completed_prods: &completed_prods,
                backpointers: &backpointers,
                memo: FxHashMap::default(),
                visiting: FxHashSet::default(),
            };
            let roots = self.extract_span_iterative(root_span, max_results, &mut ctx, work)?;
            // Read the completed chart only after deduplication and extraction.
            // A local ambiguity is evidence of two subparses, not a claim
            // that only this token sequence explains the two whole parses.
            if roots.len() > 1 {
                *ambiguity = ctx
                    .memo
                    .iter()
                    .filter(|(span, entry)| span.start < span.end && entry.values.len() > 1)
                    .map(|(span, _)| span.start..span.end)
                    .min_by_key(|range| (range.len(), range.start));
            }
            roots
        };

        let expected = if values.is_empty() {
            let mut expected_set: HashSet<&str> = HashSet::new();
            let mut out: Vec<String> = Vec::new();
            work.consume(farthest_items.len())?;
            for item in &farthest_items {
                let prod = &productions[item.prod];
                if item.dot < prod.rhs.len() {
                    if let Symbol::Terminal { label, .. } = &prod.rhs[item.dot] {
                        if expected_set.insert(label.as_ref()) {
                            out.push(label.to_string());
                        }
                    }
                }
            }
            for &nt in &predicted_at_farthest {
                work.consume(self.rules_by_lhs[nt.0 as usize].len())?;
                for &prod_idx in &self.rules_by_lhs[nt.0 as usize] {
                    if let Some(Symbol::Terminal { label, .. }) = productions[prod_idx].rhs.first()
                    {
                        if expected_set.insert(label.as_ref()) {
                            out.push(label.to_string());
                        }
                    }
                }
            }
            out
        } else {
            Vec::new()
        };

        let report = EarleyReport {
            position: farthest_pos,
            expected,
            resource_limit: None,
            unconsumed: if values.is_empty() {
                tokens[farthest_pos..].to_vec()
            } else {
                Vec::new()
            },
        };

        Ok((values, report))
    }

    /// Iteratively extract up to `root_limit` distinct semantic values for `root_span`.
    ///
    /// Maintains an explicit heap stack of `SpanFrame`s so deeply nested parse
    /// trees cannot overflow the native thread stack. Memoized entries track
    /// whether extraction was complete; if a parent needs more distinct values
    /// after observing a cap-truncated child (`!complete`), it doubles the child
    /// extraction limit and re-expands lazily until either `req_limit` distinct
    /// values are found or all children are complete.
    fn extract_span_iterative(
        &self,
        root_span: SpanKey,
        root_limit: usize,
        ctx: &mut ExtractCtx<'_, T, V>,
        work: &mut Budget,
    ) -> Result<Vec<Arc<V>>, ResourceLimit> {
        let mut stack: Vec<SpanFrame<T, V>> = Vec::new();
        let mut children_buf: Vec<ChildValue<T, V>> = Vec::new();

        // Seed root frame.
        ctx.visiting.insert(root_span);
        stack.push(SpanFrame {
            span: root_span,
            req_limit: root_limit,
            child_limit: root_limit.max(1),
            prods: ctx
                .completed_prods
                .get(&root_span)
                .cloned()
                .unwrap_or_default(),
            prod_pos: 0,
            cur_prod: 0,
            splits: Vec::new(),
            split_stack: Vec::new(),
            nullary_pending: false,
            phase: FramePhase::NextProd,
            out: Vec::new(),
            hit_cycle: false,
            saw_incomplete_child: false,
            stopped_early: false,
        });

        let mut root_result: Vec<Arc<V>> = Vec::new();

        'outer: while !stack.is_empty() {
            work.consume(1)?;
            // Decide whether we need to push a child frame or finish the top frame.
            let mut push_child: Option<(SpanKey, usize)> = None;
            let mut finish_top = false;

            {
                let frame = stack.last_mut().unwrap();
                match &mut frame.phase {
                    FramePhase::NextProd => {
                        if frame.stopped_early || frame.prod_pos >= frame.prods.len() {
                            if !frame.stopped_early
                                && frame.out.len() < frame.req_limit
                                && frame.saw_incomplete_child
                            {
                                let next_limit = frame.child_limit.saturating_mul(2);
                                if next_limit > frame.child_limit {
                                    frame.child_limit = next_limit;
                                    frame.prod_pos = 0;
                                    frame.saw_incomplete_child = false;
                                    frame.hit_cycle = false;
                                    continue 'outer;
                                }
                            }
                            finish_top = true;
                        } else {
                            let cur_prod = frame.prods[frame.prod_pos];
                            frame.prod_pos += 1;
                            let arity = self.productions[cur_prod].rhs.len();
                            work.consume(arity)?;
                            frame.cur_prod = cur_prod;
                            frame.splits.clear();
                            frame.splits.resize(arity + 1, 0);
                            frame.splits[arity] = frame.span.end;
                            frame.split_stack.clear();
                            if arity == 0 {
                                frame.nullary_pending = frame.span.start == frame.span.end;
                            } else {
                                frame.nullary_pending = false;
                                frame.split_stack.push((arity, 0));
                            }
                            frame.phase = FramePhase::NextSplit;
                        }
                    }
                    FramePhase::NextSplit => {
                        let arity = self.productions[frame.cur_prod].rhs.len();
                        if frame.nullary_pending {
                            frame.nullary_pending = false;
                            frame.phase = FramePhase::ResolveChild {
                                resolve_idx: 0,
                                slots: Vec::new(),
                            };
                        } else {
                            let mut found_split = false;
                            while let Some((dot, mid_idx)) = frame.split_stack.last_mut() {
                                work.consume(1)?;
                                let cur_dot = *dot;
                                let cur_mid_idx = *mid_idx;
                                let key = PartialKey {
                                    prod: frame.cur_prod,
                                    dot: cur_dot,
                                    origin: frame.span.start,
                                    end: frame.splits[cur_dot],
                                };
                                let mids = ctx
                                    .backpointers
                                    .get(&key)
                                    .map(|v| v.as_slice())
                                    .unwrap_or(&[]);
                                if cur_mid_idx >= mids.len() {
                                    frame.split_stack.pop();
                                    continue;
                                }
                                *mid_idx += 1;
                                let mid = mids[cur_mid_idx];
                                frame.splits[cur_dot - 1] = mid;
                                if cur_dot == 1 {
                                    if mid == frame.span.start {
                                        found_split = true;
                                        break;
                                    }
                                } else {
                                    frame.split_stack.push((cur_dot - 1, 0));
                                }
                            }
                            if found_split {
                                frame.phase = FramePhase::ResolveChild {
                                    resolve_idx: 0,
                                    slots: Vec::with_capacity(arity),
                                };
                            } else {
                                frame.phase = FramePhase::NextProd;
                            }
                        }
                    }
                    FramePhase::ResolveChild { resolve_idx, slots } => {
                        let prod = &self.productions[frame.cur_prod];
                        let mut skip_split = false;
                        while *resolve_idx < prod.rhs.len() {
                            work.consume(1)?;
                            let start = frame.splits[*resolve_idx];
                            let end = frame.splits[*resolve_idx + 1];
                            match &prod.rhs[*resolve_idx] {
                                Symbol::Terminal { .. } => {
                                    debug_assert_eq!(end, start + 1);
                                    slots.push(ChildSlot::Token(ctx.tokens[start].clone()));
                                    *resolve_idx += 1;
                                }
                                Symbol::NonTerminal(nt) => {
                                    let child_span = SpanKey {
                                        nt: *nt,
                                        start,
                                        end,
                                    };
                                    let child_req = frame.child_limit;
                                    if let Some(entry) = ctx.memo.get(&child_span) {
                                        if entry.complete || entry.limit_used >= child_req {
                                            let take = entry.values.len().min(child_req);
                                            let child_complete =
                                                entry.complete && entry.values.len() <= child_req;
                                            if !child_complete {
                                                frame.saw_incomplete_child = true;
                                            }
                                            if take == 0 {
                                                skip_split = true;
                                                break;
                                            }
                                            work.consume(take)?;
                                            slots.push(ChildSlot::Values(
                                                entry.values[..take].to_vec(),
                                            ));
                                            *resolve_idx += 1;
                                            continue;
                                        }
                                    }
                                    if ctx.visiting.contains(&child_span) {
                                        frame.hit_cycle = true;
                                        skip_split = true;
                                        break;
                                    }
                                    push_child = Some((child_span, child_req));
                                    break;
                                }
                            }
                        }
                        if skip_split {
                            frame.phase = FramePhase::NextSplit;
                        } else if push_child.is_none() && *resolve_idx == prod.rhs.len() {
                            // All child slots resolved and non-empty: enumerate Cartesian product.
                            let arity = slots.len();
                            let mut odometer = vec![0usize; arity];
                            loop {
                                // Count attempts even when the action rejects a branch
                                // or the result duplicates a previously extracted value.
                                work.consume(1 + arity + frame.out.len())?;
                                children_buf.clear();
                                for (k, slot) in slots.iter().enumerate() {
                                    match slot {
                                        ChildSlot::Token(tok) => {
                                            children_buf.push(ChildValue::Token(tok.clone()));
                                        }
                                        ChildSlot::Values(vs) => {
                                            children_buf
                                                .push(ChildValue::Value(vs[odometer[k]].clone()));
                                        }
                                    }
                                }
                                if let Some(val) = invoke_action(&prod.action, &children_buf) {
                                    if !frame.out.iter().any(|existing| {
                                        Arc::ptr_eq(existing, &val)
                                            || existing.as_ref() == val.as_ref()
                                    }) {
                                        frame.out.push(val);
                                        if frame.out.len() >= frame.req_limit {
                                            frame.stopped_early = true;
                                            break;
                                        }
                                    }
                                }
                                // Increment odometer from rightmost value slot.
                                let mut advanced = false;
                                for k in (0..arity).rev() {
                                    if let ChildSlot::Values(vs) = &slots[k] {
                                        if odometer[k] + 1 < vs.len() {
                                            odometer[k] += 1;
                                            for item in &mut odometer[(k + 1)..arity] {
                                                *item = 0;
                                            }
                                            advanced = true;
                                            break;
                                        }
                                    }
                                }
                                if !advanced {
                                    break;
                                }
                            }
                            if frame.stopped_early {
                                frame.phase = FramePhase::NextProd;
                            } else {
                                frame.phase = FramePhase::NextSplit;
                            }
                        }
                    }
                }
            }

            if let Some((child_span, child_req)) = push_child {
                work.consume(ctx.completed_prods.get(&child_span).map_or(0, Vec::len))?;
                ctx.visiting.insert(child_span);
                stack.push(SpanFrame {
                    span: child_span,
                    req_limit: child_req,
                    child_limit: child_req.max(1),
                    prods: ctx
                        .completed_prods
                        .get(&child_span)
                        .cloned()
                        .unwrap_or_default(),
                    prod_pos: 0,
                    cur_prod: 0,
                    splits: Vec::new(),
                    split_stack: Vec::new(),
                    nullary_pending: false,
                    phase: FramePhase::NextProd,
                    out: Vec::new(),
                    hit_cycle: false,
                    saw_incomplete_child: false,
                    stopped_early: false,
                });
            } else if finish_top {
                let frame = stack.pop().unwrap();
                ctx.visiting.remove(&frame.span);
                let complete =
                    !frame.hit_cycle && !frame.saw_incomplete_child && !frame.stopped_early;
                if !frame.hit_cycle {
                    let should_update = match ctx.memo.get(&frame.span) {
                        None => true,
                        Some(old) => {
                            !old.complete && (complete || frame.req_limit > old.limit_used)
                        }
                    };
                    if should_update {
                        ctx.memo.insert(
                            frame.span,
                            MemoEntry {
                                values: frame.out.clone(),
                                complete,
                                limit_used: frame.req_limit,
                            },
                        );
                    }
                }
                if let Some(parent) = stack.last_mut() {
                    if frame.hit_cycle {
                        parent.hit_cycle = true;
                    }
                    if frame.stopped_early || frame.saw_incomplete_child {
                        parent.saw_incomplete_child = true;
                    }
                    if frame.out.is_empty() {
                        parent.phase = FramePhase::NextSplit;
                    } else if let FramePhase::ResolveChild { resolve_idx, slots } =
                        &mut parent.phase
                    {
                        slots.push(ChildSlot::Values(frame.out));
                        *resolve_idx += 1;
                    } else {
                        unreachable!("parent frame must be resolving a child");
                    }
                } else {
                    root_result = frame.out;
                }
            }
        }

        Ok(root_result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn oversized_input_is_rejected_without_copying_a_diagnostic_tail() {
        let mut g = GrammarBuilder::<u8, ()>::new();
        let s = g.new_nonterminal("S");
        g.add_production(s, vec![], |_| ());
        let grammar = g.compile(s);
        let input = vec![0; BLOCK_TOKENS.limit + 1];
        for (values, report) in [
            grammar.full_parses(&input, 2),
            grammar.full_parses_with_keys(&input, &vec![0; input.len()], 2),
        ] {
            assert!(values.is_empty());
            assert_eq!(report.resource_limit, Some(BLOCK_TOKENS));
            assert!(report.unconsumed.is_empty());
        }
    }

    #[test]
    fn duplicate_items_and_splits_are_free_but_distinct_ones_are_bounded() {
        let mut g = GrammarBuilder::<u8, ()>::new();
        let s = g.new_nonterminal("S");
        g.add_production(s, vec![Symbol::NonTerminal(s); 2], |_| ());
        let mut chart = Chart::new(&g.productions, 1).unwrap();
        chart.items.consume(CHART_ITEMS.limit - 1).unwrap();
        chart.splits.consume(BACKPOINTERS.limit - 1).unwrap();
        let mut seen = FxHashSet::default();
        let item = EarleyItem {
            prod: 0,
            origin: 0,
            dot: 1,
        };
        chart.advance(item, 0, 1, &mut seen).unwrap();
        chart.advance(item, 0, 1, &mut seen).unwrap();
        assert_eq!(chart.advance(item, 1, 1, &mut seen), Err(BACKPOINTERS));
        assert_eq!(chart.insert(1, item, &mut seen), Err(CHART_ITEMS));
        assert_eq!(chart.columns[1].len(), 1);
    }

    #[test]
    fn exhausted_extraction_never_returns_a_partial_answer() {
        let mut g = GrammarBuilder::<u8, usize>::new();
        let s = g.new_nonterminal("S");
        g.add_production(s, vec![], |_| 1);
        g.add_production(s, vec![], |_| 2);
        let grammar = g.compile(s);
        let mut work = PARSE_WORK.budget();
        let (values, _) = grammar.try_full_parses(&[], None, 2, &mut work).unwrap();
        assert_eq!(values.len(), 2);
        let mut short = PARSE_WORK.budget();
        short.consume(work.remaining() + 1).unwrap();
        let (values, report) = grammar.full_parses_impl(&[], None, 2, &mut short);
        assert!(values.is_empty());
        assert_eq!(report.resource_limit, Some(PARSE_WORK));
    }
}
