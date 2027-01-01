//! Versioned model inputs, mirrored by `tools/training/decisions.py`.
//! They convey neither premise identifiers nor permission to use a fact.

use crate::relevance::symbols::Symbol;
use crate::{PremiseSource, SolverPremise, SolverProblem, SolverTaskMode};
use felix_core::{CanonicalTerm, CoreIntrinsicTag};
use std::collections::{BTreeMap, BTreeSet};

/// Bump when the v1 fields, traversal, encoding or limits change.
pub const FEATURE_VERSION: u8 = 1;
pub const TERM_WIDTH: usize = 32;
/// Wider inputs retain their problem summary but omit Tier-1 `ScheduleRequest::premises`.
pub const MAX_PREMISES: usize = 1024;
/// Maximum distinct anonymous symbol IDs emitted per formula in rich symbol features.
pub const MAX_FORMULA_SYMBOLS: usize = 128;
/// Maximum distinct anonymous symbol IDs emitted for `goal ∪ local hypotheses`.
pub const MAX_CONTEXT_SYMBOLS: usize = 512;
/// Direct rich premise encoding limit in Tier-2/3 before switching to SInE coarse-filter + rerank.
pub const MAX_DEEP_DIRECT_PREMISES: usize = 4096;
/// Maximum SInE coarse-filtered candidates passed to `Advisor::premises_rich` on huge theories.
pub const MAX_SINE_RERANK_PREMISES: usize = 2048;

/// Anonymous, problem-local symbol features for the goal and local context.
///
/// Every distinct `Global`, non-`Empty` `Intrinsic`, and ambient free variable receives a
/// deterministic 1-based `u32` ID assigned strictly by first appearance in canonical preorder
/// (`goal`, then local hypotheses, then candidate premises) — never a pointer or global name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoalSymbolFeatures {
    /// Anonymous symbol ID aligned position-for-position with [`ProblemFeatures::goal`] (`0` for
    /// connectives, local binders, `Empty`, and padding).
    pub term_symbols: [u32; TERM_WIDTH],
    /// Sorted, deduplicated anonymous symbol IDs occurring anywhere in `goal`.
    pub symbols: Vec<u32>,
    pub symbols_truncated: bool,
    /// Sorted, deduplicated anonymous symbol IDs occurring in `goal ∪ ctx.hypotheses()`.
    pub context_symbols: Vec<u32>,
    pub context_truncated: bool,
}

/// Anonymous, problem-local symbol and goal co-occurrence features for one candidate premise.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PremiseSymbolFeatures {
    /// Anonymous symbol ID aligned position-for-position with [`PremiseFeatures::term`].
    pub term_symbols: [u32; TERM_WIDTH],
    /// Sorted, deduplicated anonymous symbol IDs occurring anywhere in this premise.
    pub symbols: Vec<u32>,
    pub symbols_truncated: bool,
    /// Distinct symbols shared with `goal`.
    pub goal_overlap: u32,
    /// Distinct symbols shared with `goal ∪ ctx.hypotheses()`.
    pub context_overlap: u32,
    /// Total distinct symbols in this premise (before `MAX_FORMULA_SYMBOLS` truncation).
    pub unique_symbols: u32,
    /// `|P ∩ G| * 1000 / |P ∪ G|` in `0..=1000`.
    pub goal_jaccard_milli: u16,
    /// `|P ∩ G| * 1000 / |G|` in `0..=1000`.
    pub goal_coverage_milli: u16,
    /// `|P ∩ G| * 1000 / |P|` in `0..=1000`.
    pub premise_coverage_milli: u16,
    /// IDF-weighted co-occurrence `∑_{s ∈ P ∩ (G ∪ H)} (1024 / df(s).max(1))`.
    pub rare_overlap_score: u32,
    /// SInE distance (`0..=254`, `255` when not computed or unreachable).
    pub sine_level: u8,
    /// Whether the premise's conclusion or definition head symbol appears in `goal ∪ hypotheses`.
    pub head_matches_goal: bool,
}

/// Counts describe the solver's current view and saturate at u32::MAX.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProblemFeatures {
    pub version: u8,
    /// 0 for a theorem, 1 for a contradiction.
    pub mode: u8,
    pub binders: u32,
    pub hypotheses: u32,
    pub premises: u32,
    /// Left-first preorder of constructor tags, padded with zeros.
    pub goal: [u8; TERM_WIDTH],
    pub truncated: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PremiseFeatures {
    pub version: u8,
    pub foundation: bool,
    /// Same encoding as [ProblemFeatures::goal].
    pub term: [u8; TERM_WIDTH],
    pub truncated: bool,
}

pub(crate) fn problem<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> ProblemFeatures {
    let count = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
    let (goal, truncated) = prefix(p.goal.term());
    ProblemFeatures {
        version: FEATURE_VERSION,
        mode: match p.task_mode {
            SolverTaskMode::Theorem => 0,
            SolverTaskMode::Contradiction => 1,
        },
        binders: count(p.ctx.types().len()),
        hypotheses: count(p.ctx.hypotheses().len()),
        premises: count(p.premises.len()),
        goal,
        truncated,
    }
}

pub(crate) fn premise<G: Clone + Ord>(p: &SolverPremise<'_, G>) -> PremiseFeatures {
    let (term, truncated) = prefix(p.fact.term());
    PremiseFeatures {
        version: FEATURE_VERSION,
        foundation: matches!(p.source, PremiseSource::Foundation(_)),
        term,
        truncated,
    }
}

// Count occurrences, not pointer identities. A shared DAG and an unshared copy
// have the same prefix. Each step pops one reference and pushes at most two.
fn prefix<G>(root: &CanonicalTerm<G>) -> ([u8; TERM_WIDTH], bool) {
    let mut stack = [root; TERM_WIDTH + 1];
    let mut len = 1;
    let mut tags = [0; TERM_WIDTH];
    for tag in &mut tags {
        if len == 0 {
            break;
        }
        len -= 1;
        let node = stack[len];
        *tag = constructor(node);
        for child in crate::dag::children(node).rev() {
            stack[len] = child;
            len += 1;
        }
    }
    (tags, len != 0)
}

// FLXINP01 term tags without any payload, type, global, index or literal.
fn constructor<G>(term: &CanonicalTerm<G>) -> u8 {
    use CanonicalTerm::*;
    match term {
        Bound(_) => 16,
        Global(_) => 17,
        Intrinsic(_) => 18,
        LogicalSelect(_) => 19,
        OpaqueInteger(_) => 20,
        App(..) => 21,
        Lam(..) => 22,
        Falsum => 23,
        Truth => 24,
        Not(_) => 25,
        And(..) => 26,
        Or(..) => 27,
        Imp(..) => 28,
        Eq(..) => 29,
        Forall(..) => 30,
        Exists(..) => 31,
    }
}

fn node_symbol<G: Clone>(node: &CanonicalTerm<G>, depth: usize) -> Option<Symbol<G>> {
    match node {
        CanonicalTerm::Global(g) => Some(Symbol::Global(g.clone())),
        CanonicalTerm::Bound(i) if *i >= depth => Some(Symbol::Ambient(*i - depth)),
        CanonicalTerm::Intrinsic(tag) if *tag != CoreIntrinsicTag::Empty => {
            Some(Symbol::Intrinsic(*tag))
        }
        _ => None,
    }
}

fn intern_sym<G: Ord>(sym: Symbol<G>, table: &mut BTreeMap<Symbol<G>, u32>) -> u32 {
    let next = (table.len() as u32).saturating_add(1);
    *table.entry(sym).or_insert(next)
}

fn prefix_symbols<G: Clone + Ord>(
    root: &CanonicalTerm<G>,
    table: &mut BTreeMap<Symbol<G>, u32>,
) -> [u32; TERM_WIDTH] {
    let mut stack = [(root, 0usize); TERM_WIDTH + 1];
    let mut len = 1usize;
    let mut ids = [0u32; TERM_WIDTH];
    for slot in &mut ids {
        if len == 0 {
            break;
        }
        len -= 1;
        let (node, depth) = stack[len];
        if let Some(sym) = node_symbol(node, depth) {
            *slot = intern_sym(sym, table);
        }
        let next_depth = depth.saturating_add(usize::from(crate::dag::binds(node)));
        for child in crate::dag::children(node).rev() {
            stack[len] = (child, next_depth);
            len += 1;
        }
    }
    ids
}

fn collect_all_sym_ids<G: Clone + Ord>(
    root: &CanonicalTerm<G>,
    table: &mut BTreeMap<Symbol<G>, u32>,
    out: &mut BTreeSet<u32>,
    visit: &mut impl FnMut() -> Option<()>,
) -> Option<()> {
    crate::dag::scoped(root, 0, |node, depth| {
        visit()?;
        if let Some(sym) = node_symbol(node, depth) {
            out.insert(intern_sym(sym, table));
        }
        Some(())
    })
}

fn head_matches_context<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
    table: &BTreeMap<Symbol<G>, u32>,
    ctx_ids: &BTreeSet<u32>,
) -> bool {
    let mut cur = term;
    let mut depth = 0usize;
    let mut steps = 0usize;
    loop {
        if steps >= 64 {
            break;
        }
        steps += 1;
        match cur {
            CanonicalTerm::Forall(_, body) => {
                depth = depth.saturating_add(1);
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(_, concl) => {
                cur = concl.as_ref();
            }
            CanonicalTerm::Not(inner) => {
                cur = inner.as_ref();
            }
            _ => break,
        }
    }
    let check = |mut head: &CanonicalTerm<G>, d: usize| -> bool {
        let mut spine = 0usize;
        while let CanonicalTerm::App(f, _) = head {
            if spine >= 64 {
                return false;
            }
            spine += 1;
            head = f.as_ref();
        }
        node_symbol(head, d)
            .and_then(|sym| table.get(&sym).copied())
            .is_some_and(|id| ctx_ids.contains(&id))
    };
    match cur {
        CanonicalTerm::Eq(_, l, r) => check(l, depth) || check(r, depth),
        _ => check(cur, depth),
    }
}

fn milli_ratio(num: usize, den: usize) -> u16 {
    if den == 0 {
        return 0;
    }
    ((num as u128).saturating_mul(1000) / (den as u128)).min(1000) as u16
}

fn truncate_set(set: &BTreeSet<u32>, max_len: usize) -> (Vec<u32>, bool) {
    let truncated = set.len() > max_len;
    let vec = set.iter().copied().take(max_len).collect();
    (vec, truncated)
}

/// Deterministically encode `goal`, local context, and selected candidate premises with
/// anonymous problem-local symbol IDs and symbol co-occurrence/overlap signals.
///
/// If `pre_encoded` is `Some`, reuses those already-encoded v1 [`PremiseFeatures`] without
/// re-scanning `prefix()`. `selected_indices` are indices into `p.premises`; `sine_levels`
/// (optional) maps each position to its SInE depth (`0..=254`, `255` = unknown/unreachable), and
/// `corpus_occ` (optional, from a full-theory `SymbolGraph`) provides corpus-wide document
/// frequencies for IDF weighting even after SInE coarse filtering.
#[allow(clippy::too_many_arguments)]
pub(crate) fn encode_rich_premises_with_prems<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    selected_indices: &[usize],
    pre_encoded: Option<&[PremiseFeatures]>,
    sine_levels: Option<&[u8]>,
    corpus_occ: Option<&BTreeMap<Symbol<G>, usize>>,
    mut visit: impl FnMut() -> Option<()>,
) -> Option<(
    GoalSymbolFeatures,
    Vec<PremiseFeatures>,
    Vec<PremiseSymbolFeatures>,
)> {
    let mut table: BTreeMap<Symbol<G>, u32> = BTreeMap::new();

    // 1. Assign IDs from `goal` first (prefix, then full DAG), then local hypotheses.
    let goal_term_symbols = prefix_symbols(p.goal.term(), &mut table);
    let mut goal_set = BTreeSet::new();
    collect_all_sym_ids(p.goal.term(), &mut table, &mut goal_set, &mut visit)?;

    let mut ctx_set = goal_set.clone();
    for hyp in p.ctx.hypotheses() {
        collect_all_sym_ids(hyp.term(), &mut table, &mut ctx_set, &mut visit)?;
    }
    let (goal_symbols_vec, goal_truncated) = truncate_set(&goal_set, MAX_FORMULA_SYMBOLS);
    let (ctx_symbols_vec, ctx_truncated) = truncate_set(&ctx_set, MAX_CONTEXT_SYMBOLS);
    let goal_features = GoalSymbolFeatures {
        term_symbols: goal_term_symbols,
        symbols: goal_symbols_vec,
        symbols_truncated: goal_truncated,
        context_symbols: ctx_symbols_vec,
        context_truncated: ctx_truncated,
    };

    // 2. Encode each candidate premise and collect document frequencies.
    let n = selected_indices.len();
    let mut prem_features = if let Some(existing) = pre_encoded {
        debug_assert_eq!(existing.len(), n);
        Vec::new()
    } else {
        Vec::with_capacity(n)
    };
    let mut prem_prefix_syms = Vec::with_capacity(n);
    let mut prem_sym_sets: Vec<BTreeSet<u32>> = Vec::with_capacity(n);
    let mut local_df: BTreeMap<u32, u32> = BTreeMap::new();

    for &orig_ix in selected_indices {
        let sp = &p.premises[orig_ix];
        if pre_encoded.is_none() {
            prem_features.push(premise(sp));
        }
        let t_syms = prefix_symbols(sp.fact.term(), &mut table);
        prem_prefix_syms.push(t_syms);
        let mut syms = BTreeSet::new();
        collect_all_sym_ids(sp.fact.term(), &mut table, &mut syms, &mut visit)?;
        if corpus_occ.is_none() {
            for &id in &syms {
                *local_df.entry(id).or_insert(0) += 1;
            }
        }
        prem_sym_sets.push(syms);
    }

    // Build ID -> document frequency map (preferring corpus-wide SInE counts when supplied).
    let df_by_id: BTreeMap<u32, u32> = if let Some(occ) = corpus_occ {
        table
            .iter()
            .filter_map(|(sym, &id)| {
                occ.get(sym)
                    .copied()
                    .map(|c| (id, u32::try_from(c).unwrap_or(u32::MAX)))
            })
            .collect()
    } else {
        local_df
    };

    // 3. Compute overlap, Jaccard, coverage, IDF score, and head-match signals per candidate.
    let g_len = goal_set.len();
    let mut prem_sym_features = Vec::with_capacity(n);
    for (pos, (&orig_ix, (term_symbols, syms))) in selected_indices
        .iter()
        .zip(prem_prefix_syms.into_iter().zip(prem_sym_sets))
        .enumerate()
    {
        let p_len = syms.len();
        let mut goal_ov = 0usize;
        let mut ctx_ov = 0usize;
        let mut rare_score = 0u32;
        for &id in &syms {
            if goal_set.contains(&id) {
                goal_ov += 1;
            }
            if ctx_set.contains(&id) {
                ctx_ov += 1;
                let df = df_by_id.get(&id).copied().unwrap_or(1).max(1);
                rare_score = rare_score.saturating_add(1024 / df);
            }
        }
        let union_len = p_len + g_len - goal_ov;
        let (sym_vec, sym_trunc) = truncate_set(&syms, MAX_FORMULA_SYMBOLS);
        let sine_level = sine_levels
            .and_then(|lv| lv.get(pos).copied())
            .unwrap_or(u8::MAX);
        let head_hit = head_matches_context(p.premises[orig_ix].fact.term(), &table, &ctx_set);
        prem_sym_features.push(PremiseSymbolFeatures {
            term_symbols,
            symbols: sym_vec,
            symbols_truncated: sym_trunc,
            goal_overlap: u32::try_from(goal_ov).unwrap_or(u32::MAX),
            context_overlap: u32::try_from(ctx_ov).unwrap_or(u32::MAX),
            unique_symbols: u32::try_from(p_len).unwrap_or(u32::MAX),
            goal_jaccard_milli: milli_ratio(goal_ov, union_len),
            goal_coverage_milli: milli_ratio(goal_ov, g_len),
            premise_coverage_milli: milli_ratio(goal_ov, p_len),
            rare_overlap_score: rare_score,
            sine_level,
            head_matches_goal: head_hit,
        });
    }

    Some((goal_features, prem_features, prem_sym_features))
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_core::{
        checked_foundation, CanonicalTerm::*, CoreType, FoundationAxiomTag, GlobalTyping,
    };
    use felix_kernel::ProofContext;
    use std::sync::Arc;

    fn padded(tags: &[u8]) -> [u8; 32] {
        let mut output = [0; 32];
        output[..tags.len()].copy_from_slice(tags);
        output
    }

    // Same selected view as tools/test_training_decisions.py.
    #[test]
    fn version_one_selected_view() {
        let typing = GlobalTyping::from_lookup(|_: &u32| Some(CoreType::Set));
        let ctx = ProofContext::root(checked_foundation().unwrap(), typing);
        let tag = FoundationAxiomTag::DoubleNegationElim;
        let axiom = ctx.foundation().axiom_frozen(tag).eliminate_void::<u32>();
        let fact = ctx.scoped_term(&Truth).unwrap().close().unwrap();
        let premises = [
            SolverPremise {
                name: "irrelevant",
                source: PremiseSource::Foundation(tag),
                fact: &axiom,
            },
            SolverPremise {
                name: "another",
                source: PremiseSource::Imported,
                fact: &fact,
            },
        ];
        let ctx = ctx.extend_binder(CoreType::Set);
        let ctx = ctx.extend_hypothesis(ctx.scoped_term(&Truth).unwrap());
        let eq = Eq(CoreType::Set, Arc::new(Bound(0)), Arc::new(Global(7)));
        let goal = ctx
            .scoped_term(&Imp(Arc::new(eq), Arc::new(Truth)))
            .unwrap();
        let mut view = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &premises,
            task_mode: SolverTaskMode::Theorem,
            import_base: 1,
        };
        let summary = ProblemFeatures {
            version: 1,
            mode: 0,
            binders: 1,
            hypotheses: 1,
            premises: 2,
            goal: padded(&[28, 29, 16, 17, 24]),
            truncated: false,
        };
        assert_eq!(problem(&view), summary);
        view.task_mode = SolverTaskMode::Contradiction;
        assert_eq!(problem(&view), ProblemFeatures { mode: 1, ..summary });
        assert_eq!(
            premise(&premises[0]),
            PremiseFeatures {
                version: 1,
                foundation: true,
                term: padded(&[30, 28, 25, 25, 16, 16]),
                truncated: false,
            }
        );
        assert_eq!(
            premise(&premises[1]),
            PremiseFeatures {
                version: 1,
                foundation: false,
                term: padded(&[24]),
                truncated: false,
            }
        );
    }

    #[test]
    fn bounded_occurrences_and_exact_fit() {
        struct Opaque;
        let leaf = Arc::new(Global(Opaque));
        let mut shared = Arc::new(And(leaf.clone(), leaf.clone()));
        assert_eq!(prefix(&shared), (padded(&[26, 17, 17]), false));
        for _ in 0..128 {
            shared = Arc::new(And(shared.clone(), shared));
        }
        assert_eq!(prefix(&shared), ([26; 32], true));

        let mut chain = leaf;
        for _ in 0..31 {
            chain = Arc::new(Not(chain));
        }
        let mut expected = [25; 32];
        expected[31] = 17;
        assert_eq!(prefix(&chain), (expected, false));
        assert_eq!(prefix(&Not(chain)), ([25; 32], true));
    }

    #[test]
    fn rich_symbol_features_distinguish_globals_and_are_alpha_renaming_invariant() {
        let make_features = |g_rel: u32, g_a: u32, g_b: u32, g_noise: u32| {
            let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
            let typing = GlobalTyping::from_lookup(move |id: &u32| {
                if *id == g_rel || *id == g_noise {
                    Some(s2p.clone())
                } else {
                    Some(CoreType::Set)
                }
            });
            let ctx = ProofContext::root(checked_foundation().unwrap(), typing);
            let goal_t = App(Arc::new(Global(g_rel)), Arc::new(Global(g_a)));
            let rel_t = Forall(
                CoreType::Set,
                Arc::new(Imp(
                    Arc::new(App(Arc::new(Global(g_noise)), Arc::new(Bound(0)))),
                    Arc::new(App(Arc::new(Global(g_rel)), Arc::new(Bound(0)))),
                )),
            );
            let noise_t = App(Arc::new(Global(g_noise)), Arc::new(Global(g_b)));
            let f_rel = ctx.scoped_term(&rel_t).unwrap().close().unwrap();
            let f_noise = ctx.scoped_term(&noise_t).unwrap().close().unwrap();
            let prems = [
                SolverPremise {
                    name: "rel",
                    source: PremiseSource::Imported,
                    fact: &f_rel,
                },
                SolverPremise {
                    name: "noise",
                    source: PremiseSource::Imported,
                    fact: &f_noise,
                },
            ];
            let goal = ctx.scoped_term(&goal_t).unwrap();
            let view = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &prems,
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            encode_rich_premises_with_prems(&view, &[0, 1], None, None, None, || Some(())).unwrap()
        };

        let (g1, _, p1) = make_features(10, 11, 12, 13);
        let (g2, _, p2) = make_features(999, 500, 1, 42);
        // Alpha-renaming global identifiers produces bit-for-bit identical anonymous features!
        assert_eq!(g1, g2);
        assert_eq!(p1, p2);
        // Goal `g_rel @ g_a` has two distinct anonymous symbol IDs (1 and 2) aligned with [App, Global, Global].
        assert_eq!(&g1.term_symbols[..4], &[0, 1, 2, 0]);
        assert_eq!(g1.symbols, vec![1, 2]);
        // Relevant premise overlaps `g_rel` (ID 1), matches goal head, and has higher rare score than noise!
        assert_eq!(p1[0].goal_overlap, 1);
        assert!(p1[0].head_matches_goal);
        assert!(p1[0].rare_overlap_score > p1[1].rare_overlap_score);
        assert_eq!(p1[1].goal_overlap, 0);
        assert!(!p1[1].head_matches_goal);
    }
}
