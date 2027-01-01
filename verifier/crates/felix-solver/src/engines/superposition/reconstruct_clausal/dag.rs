//! Build ground lemmas topologically, sharing reused proofs through cuts.

use super::ground::{ground_lit, ground_term, lift_ground_subst};
use super::inference::reconstruct_step;
use super::sequent::prove_flipped_neg_eq;
use super::skolem::SkolemState;
use super::spines::{extract_and_spine, spine_source_of, HoistedSpines, SpineSource};
use super::topology::{collect_refutation_topo_and_skolems, SkolemScan};
use crate::engines::superposition::calculus::{ClauseArena, SatAtom, SplitPart, StepOrigin};
use crate::engines::superposition::cnf::CnfStep;
use crate::engines::superposition::term::{ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymTable};
use crate::reconstruct::{ProofReconstructor, ReconstructError};
use felix_core::ScopedCheckedCore;
use felix_kernel::{BuiltProof, ProofContext};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};

pub(super) type GroundClauseKey = (ClauseId, Vec<FoLit>);

#[derive(Clone, Debug)]
pub(super) struct LemmaRef {
    pub(super) level: usize,
    /// `AndElimLeft` (`false`) / `AndElimRight` (`true`) projection path from a bundled
    /// conjunction hypothesis at `level` down to this lemma (empty for direct cuts).
    pub(super) proj: Vec<bool>,
}

impl LemmaRef {
    #[inline]
    pub(super) fn direct(level: usize) -> Self {
        Self {
            level,
            proj: Vec::new(),
        }
    }
}

enum HNode {
    Leaf(usize),
    Branch(Box<HNode>, Box<HNode>),
}

const MAX_HUFFMAN_HEIGHT: usize = 16;

fn build_balanced_tree(indices: &[usize]) -> HNode {
    if indices.len() == 1 {
        return HNode::Leaf(indices[0]);
    }
    let mid = indices.len() / 2;
    HNode::Branch(
        Box::new(build_balanced_tree(&indices[..mid])),
        Box::new(build_balanced_tree(&indices[mid..])),
    )
}

fn build_huffman_tree(weights: &[usize]) -> HNode {
    if weights.len() <= 1 {
        return HNode::Leaf(0);
    }
    let mut nodes: Vec<Option<HNode>> = (0..weights.len()).map(|i| Some(HNode::Leaf(i))).collect();
    // Min-heap by `(weight, height, id)` for canonical deterministic Huffman merges.
    let mut heap: BinaryHeap<Reverse<(usize, usize, usize)>> = BinaryHeap::with_capacity(weights.len());
    for (i, &w) in weights.iter().enumerate() {
        heap.push(Reverse((w.max(1), 0usize, i)));
    }
    let mut max_h = 0usize;
    while heap.len() >= 2 {
        let Reverse((w1, h1, id1)) = heap.pop().unwrap();
        let Reverse((w2, h2, id2)) = heap.pop().unwrap();
        let nh = 1 + h1.max(h2);
        max_h = max_h.max(nh);
        if max_h > MAX_HUFFMAN_HEIGHT {
            // Length-clamp fallback: balanced tree guarantees height <= ceil(log2(n)) <= 7.
            let idxs: Vec<usize> = (0..weights.len()).collect();
            return build_balanced_tree(&idxs);
        }
        let n1 = nodes[id1].take().unwrap();
        let n2 = nodes[id2].take().unwrap();
        let new_id = nodes.len();
        nodes.push(Some(HNode::Branch(Box::new(n1), Box::new(n2))));
        heap.push(Reverse((w1.saturating_add(w2), nh, new_id)));
    }
    let Reverse((_, _, root_id)) = heap.pop().unwrap();
    nodes[root_id].take().unwrap()
}

fn materialize_huffman<G: Clone + Ord>(
    node: &HNode,
    items: &mut [(Vec<GroundClauseKey>, Option<BuiltProof<G>>, usize, usize)],
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize, Vec<(Vec<GroundClauseKey>, Vec<bool>)>), ReconstructError> {
    match node {
        HNode::Leaf(i) => {
            let keys = std::mem::take(&mut items[*i].0);
            let pf = items[*i].1.take().ok_or(ReconstructError::CoreCheck)?;
            let d = items[*i].2;
            Ok((pf, d, vec![(keys, Vec::new())]))
        }
        HNode::Branch(l, r) => {
            let (l_pf, l_d, mut l_paths) = materialize_huffman(l, items, rec)?;
            let (r_pf, r_d, mut r_paths) = materialize_huffman(r, items, rec)?;
            let combined = rec.prove_and_intro(l_pf, r_pf)?;
            for (_, p) in &mut l_paths {
                p.push(false);
            }
            for (_, p) in &mut r_paths {
                p.push(true);
            }
            l_paths.extend(r_paths);
            Ok((combined, 1 + l_d.max(r_d), l_paths))
        }
    }
}

fn build_and_bundle<G: Clone + Ord>(
    items: &mut [(Vec<GroundClauseKey>, Option<BuiltProof<G>>, usize, usize)],
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize, Vec<(Vec<GroundClauseKey>, Vec<bool>)>), ReconstructError> {
    if items.len() == 1 {
        let keys = std::mem::take(&mut items[0].0);
        let pf = items[0].1.take().ok_or(ReconstructError::CoreCheck)?;
        let d = items[0].2;
        return Ok((pf, d, vec![(keys, Vec::new())]));
    }
    let weights: Vec<usize> = items.iter().map(|it| it.3.max(1)).collect();
    let tree = build_huffman_tree(&weights);
    materialize_huffman(&tree, items, rec)
}

pub(super) struct GroundDagNode {
    pub(super) cid: ClauseId,
    pub(super) ground_subst: FoSubst,
    pub(super) g_lits: Vec<FoLit>,
    pub(super) key: GroundClauseKey,
    pub(super) parents: Vec<GroundClauseKey>,
}

pub(super) fn lookup_lemma_pf<G: Clone + Ord>(
    cid: ClauseId,
    lits: &[FoLit],
    state: &SkolemState<G>,
    lemma_level: &BTreeMap<GroundClauseKey, LemmaRef>,
    inlined: &mut BTreeMap<GroundClauseKey, (usize, usize, BuiltProof<G>)>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize), ReconstructError> {
    let key = (cid, lits.to_vec());
    if let Some((created_hyps, est_d, pf)) = inlined.remove(&key) {
        let shift = state
            .added_hyps
            .checked_sub(created_hyps)
            .ok_or(ReconstructError::CoreCheck)?;
        let weakened = if shift == 0 {
            pf
        } else {
            pf.weaken_hypotheses(shift)
        };
        return Ok((weakened, est_d));
    }
    let lref = lemma_level.get(&key).ok_or(ReconstructError::CoreCheck)?;
    lookup_lemma_ref(lref, state, 0, &state.ctx, rec)
}

pub(super) fn lookup_lemma_ref<G: Clone + Ord>(
    lref: &LemmaRef,
    state: &SkolemState<G>,
    extra_hyps: usize,
    ctx: &ProofContext<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize), ReconstructError> {
    let mut pf = rec.use_hypothesis_in(ctx, state.hyp_ix_from_level(lref.level, extra_hyps))?;
    for &go_right in &lref.proj {
        pf = if go_right {
            rec.prove_and_right(pf)?
        } else {
            rec.prove_and_left(pf)?
        };
    }
    Ok((pf, 1 + lref.proj.len()))
}

pub(in crate::engines::superposition) fn adaptive_direct_cut_cap(
    rem_slots: usize,
    outer_depth: usize,
    est_cuts: usize,
) -> usize {
    if rem_slots < 32 {
        0
    } else if outer_depth < 128 {
        let needed_bundles = (est_cuts.saturating_sub(rem_slots / 2) / 64)
            .clamp(8, (rem_slots / 3).max(8));
        rem_slots.saturating_sub(needed_bundles).min(680)
    } else {
        (rem_slots / 2).min(320)
    }
}

/// Reconstruct the entire ground refutation DAG linearly, inlining fanout-1 nodes (up to
/// a bounded subtree depth so kernel `maximum_depth = 2048` is never exceeded!) and binding
/// shared/deep lemmas via `Cut`, while reusing any lemmas already hoisted during Skolem opening.
/// Returns `(proof, conservative_max_depth)` so nested `AvatarExport` callers can track depth.
pub(super) fn reconstruct_refutation_dag<G: Clone + Ord>(
    topo: &[GroundDagNode],
    arena: &ClauseArena,
    base_state: &SkolemState<G>,
    outer_depth: usize,
    avatar_assumes: &HashMap<(bool, FoAtom), (usize, FoLit)>,
    avatar_comp_assumes: &HashMap<u32, usize>,
    table: &SymTable<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<(BuiltProof<G>, usize), ReconstructError> {
    let mut cur_state = base_state.clone();
    let mut lemma_level: BTreeMap<GroundClauseKey, LemmaRef> = base_state.hoisted_lemmas.clone();
    let mut lemma_by_lits: BTreeMap<Vec<FoLit>, LemmaRef> = BTreeMap::new();
    for (k, lref) in &base_state.hoisted_lemmas {
        lemma_by_lits
            .entry(k.1.clone())
            .or_insert_with(|| lref.clone());
    }

    let n = topo.len();
    let last_idx = n.saturating_sub(1);
    let mut key_to_idx: BTreeMap<&GroundClauseKey, usize> = BTreeMap::new();
    for (i, node) in topo.iter().enumerate() {
        key_to_idx.insert(&node.key, i);
    }

    // Cross-ClauseId canonicalization: map every non-empty ground clause with identical
    // `g_lits` to its earliest `topo` index (or hoisted lemma ref) and run backward
    // liveness so dead ancestor cones of duplicate ground clauses are never reconstructed!
    let mut already_hoisted = vec![false; n];
    let mut canon_idx = vec![0usize; n];
    let mut first_by_lits: BTreeMap<&[FoLit], usize> = BTreeMap::new();
    for (i, node) in topo.iter().enumerate() {
        if i < last_idx && !node.g_lits.is_empty() {
            if let Some(lref) = lemma_by_lits.get(&node.g_lits) {
                already_hoisted[i] = true;
                lemma_level.insert(node.key.clone(), lref.clone());
                canon_idx[i] = i;
            } else {
                let first = *first_by_lits.entry(node.g_lits.as_slice()).or_insert(i);
                canon_idx[i] = first;
            }
        } else {
            canon_idx[i] = i;
        }
    }

    let mut live = vec![false; n];
    let mut use_count = vec![0usize; n];
    let mut has_alias = vec![false; n];
    let mut alias_keys: Vec<Vec<GroundClauseKey>> = vec![Vec::new(); n];
    if n > 0 {
        live[last_idx] = true;
        for i in (0..n).rev() {
            if !live[i] || already_hoisted[i] {
                continue;
            }
            for pk in &topo[i].parents {
                if let Some(&pi) = key_to_idx.get(pk) {
                    if already_hoisted[pi] {
                        continue;
                    }
                    let ci = canon_idx[pi];
                    live[ci] = true;
                    use_count[ci] += 1;
                    if ci != pi {
                        has_alias[ci] = true;
                        alias_keys[ci].push(pk.clone());
                    }
                }
            }
        }
    }

    let live_count = live.iter().filter(|&&b| b).count();
    let est_cuts = (0..last_idx)
        .filter(|&i| live[i] && !already_hoisted[i] && (use_count[i] > 1 || has_alias[i]))
        .count();
    let max_bundle_size_pre: usize = 128;
    // O(n) pre-flight depth/cut impossibility check before emitting kernel proof nodes.
    // Compute exact live downstream-use pivots per `SatChain` so 0-use skipped CDCL steps
    // never cause false pre-aborts on borderline `< 200k` proofs!
    let mut sat_step_min_nodes = 0usize;
    for (i, node) in topo.iter().enumerate() {
        if live[i] && !already_hoisted[i] {
            if let StepOrigin::SatChain { steps, conflict } = &arena.get(node.cid).origin {
                let mut used_canon: HashSet<(bool, SatAtom)> =
                    HashSet::with_capacity(steps.len() + 8);
                for l in arena.sat_lits(*conflict) {
                    used_canon.insert((l.positive, l.atom.canonical_key()));
                }
                for &(pivot_idx, scid) in steps.iter().rev() {
                    let slits = arena.sat_lits(scid);
                    let Some(piv) = slits.get(pivot_idx) else {
                        continue;
                    };
                    let neg_canon = (!piv.positive, piv.atom.canonical_key());
                    if !used_canon.contains(&neg_canon) {
                        continue;
                    }
                    let w = if slits.len() == 1 { 1 } else { 2 };
                    sat_step_min_nodes = sat_step_min_nodes.saturating_add(w);
                    for (li, l) in slits.iter().enumerate() {
                        if li != pivot_idx {
                            used_canon.insert((l.positive, l.atom.canonical_key()));
                        }
                    }
                }
            }
        }
    }
    let eff_node_cap = rec.remaining_nodes().min(245_000);
    if live_count.saturating_mul(2).saturating_add(sat_step_min_nodes) > eff_node_cap
        || outer_depth.saturating_add(2 * (est_cuts / max_bundle_size_pre)) > 1980
    {
        return Err(ReconstructError::ProofNodeLimitExceeded);
    }

    let mut inlined: BTreeMap<GroundClauseKey, (usize, usize, BuiltProof<G>)> = BTreeMap::new();
    let mut cuts: Vec<(ScopedCheckedCore<G>, BuiltProof<G>)> = Vec::new();
    let mut final_pf: Option<(BuiltProof<G>, usize)> = None;
    let mut max_total_depth = 0usize;

    // Optimal shared input-spine hoisting: for premises/hypotheses structured as deep
    // conjunctions (`A1 & A2 & ... & A222`, e.g. `ALG102/107/127+1`), hoist shared
    // leading `AndRefuteLeft`/`AndRefuteRight` fork prefixes as single `Cut` hypotheses
    // so unpacking `N` conjuncts costs `O(N)` instead of `O(N^2)` `AndElim` nodes!
    let mut hoisted_spines: HoistedSpines = BTreeMap::new();
    {
        let mut prefix_counts: BTreeMap<(SpineSource, Vec<bool>), usize> = BTreeMap::new();
        let mut spine_norm_target: BTreeMap<SpineSource, u32> = BTreeMap::new();
        for (idx, node) in topo.iter().enumerate() {
            if !live[idx] || (idx < last_idx && already_hoisted[idx]) {
                continue;
            }
            if let StepOrigin::Input(meta) = &arena.get(node.cid).origin {
                if let Some(src) = spine_source_of(meta.source) {
                    let (norm_tid, path, _) = extract_and_spine(&meta.step);
                    if let Some(tid) = norm_tid {
                        spine_norm_target.insert(src, tid);
                    }
                    for d in 1..=path.len() {
                        *prefix_counts.entry((src, path[..d].to_vec())).or_insert(0) += 1;
                    }
                }
            }
        }
        let mut forks: Vec<(SpineSource, Vec<bool>, usize)> = Vec::new();
        for ((src, p), &c) in &prefix_counts {
            if c < 2 {
                continue;
            }
            let mut pl = p.clone();
            pl.push(false);
            let c_l = prefix_counts.get(&(*src, pl)).copied().unwrap_or(0);
            let mut pr = p.clone();
            pr.push(true);
            let c_r = prefix_counts.get(&(*src, pr)).copied().unwrap_or(0);
            if c_l < c && c_r < c {
                forks.push((*src, p.clone(), c));
            }
        }
        forks.sort_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.1.len().cmp(&b.1.len()))
                .then_with(|| a.1.cmp(&b.1))
        });
        for (src, p, c) in forks {
            let mut anc_len = 0usize;
            let mut anc_lvl = None;
            if let Some(src_map) = hoisted_spines.get(&src) {
                for k in (1..p.len()).rev() {
                    if let Some(&lvl) = src_map.get(&p[..k]) {
                        anc_len = k;
                        anc_lvl = Some(lvl);
                        break;
                    }
                }
            }
            let step_dist = p.len() - anc_len;
            if step_dist.saturating_mul(c - 1) <= 2 {
                continue;
            }
            let mut extra_conv = 0usize;
            let mut pf = if let Some(lvl) = anc_lvl {
                rec.use_hypothesis_in(&cur_state.ctx, cur_state.hyp_ix_from_level(lvl, 0))?
            } else {
                let raw_pf = match src {
                    SpineSource::Premise(ix) => rec.use_premise_in(&cur_state.ctx, ix)?,
                    SpineSource::Hyp(ix) => {
                        rec.use_hypothesis_in(&cur_state.ctx, cur_state.ref_ctx_hyp_ix(ix, 0))?
                    }
                };
                if let Some(&tid) = spine_norm_target.get(&src) {
                    extra_conv = 1;
                    let target = table.norm_target(tid);
                    let shifted = if cur_state.opened_binders == 0 {
                        target.clone()
                    } else {
                        felix_core::shift_canonical(cur_state.opened_binders, 0, target)
                    };
                    let target_sc = cur_state
                        .ctx
                        .scoped_term(&shifted)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    rec.prove_convert_in(&cur_state.ctx, raw_pf, &target_sc)?
                } else {
                    raw_pf
                }
            };
            for &go_right in &p[anc_len..] {
                pf = if go_right {
                    rec.prove_and_right(pf)?
                } else {
                    rec.prove_and_left(pf)?
                };
            }
            let stmt = pf.statement().clone();
            cur_state.ctx = cur_state.ctx.extend_hypothesis(stmt.clone());
            let level = cur_state.added_hyps;
            cur_state.added_hyps += 1;
            hoisted_spines.entry(src).or_default().insert(p, level);
            let cut_depth = 2 * cuts.len() + 1 + extra_conv + step_dist + 1;
            max_total_depth = max_total_depth.max(cut_depth);
            cuts.push((stmt, pf));
            if cuts.len() >= 900 || outer_depth.saturating_add(max_total_depth) > 1980 {
                return Err(ReconstructError::ProofNodeLimitExceeded);
            }
        }
    }

    // Adaptive compact bundling: reserve only the bundle slots actually needed for cold cuts
    // (`needed_bundles = (est_cuts - rem_slots/2) / 64` clamped to `[8, rem_slots/3]`) and give
    // the remaining cut depth slots (up to `680` when `outer_depth < 128`) directly to the
    // globally hottest lemmas (0 `AndElim` projection nodes per lookup!).
    let cut_slots = (1560usize.saturating_sub(outer_depth) / 2).min(760);
    let rem_slots = cut_slots.saturating_sub(cuts.len());
    let batch_cuts = est_cuts > rem_slots;
    let direct_cut_cap = adaptive_direct_cut_cap(rem_slots, outer_depth, est_cuts);
    let mut is_hot_direct = vec![false; n];
    if batch_cuts && direct_cut_cap > 0 {
        // Rank `hot_cands` by true marginal node savings (`use_count * (8 for 1-lit unit else 5)`):
        // Favor direct inlining of unit clauses in `SatChain` while retaining
        // multi-literal CDCL lemmas that have many uses.
        let mut hot_cands: Vec<(usize, usize)> = (0..last_idx)
            .filter(|&i| {
                live[i]
                    && !already_hoisted[i]
                    && (use_count[i] >= 3
                        || has_alias[i]
                        || (topo[i].g_lits.len() == 1 && use_count[i] >= 2))
            })
            .map(|i| {
                let per_use = if topo[i].g_lits.len() == 1 { 8 } else { 5 };
                (use_count[i].saturating_mul(per_use), i)
            })
            .collect();
        hot_cands.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for &(_, idx) in hot_cands.iter().take(direct_cut_cap) {
            is_hot_direct[idx] = true;
        }
    }
    let bundle_slots = rem_slots.saturating_sub(direct_cut_cap).max(1);
    let max_bundle_size: usize = if !batch_cuts {
        1
    } else {
        let cold_cuts = est_cuts.saturating_sub(direct_cut_cap);
        let mut chosen = 128usize;
        for b in [4usize, 8, 16, 32, 64, 128] {
            // Leave 50% slack for antichain flushes between DAG levels.
            if cold_cuts.saturating_mul(3) / (2 * b) <= bundle_slots {
                chosen = b;
                break;
            }
        }
        chosen
    };
    let mut direct_cuts_emitted = 0usize;

    let mut visit_order: Vec<usize> = Vec::with_capacity(n);
    if batch_cuts && n > 1 {
        let mut dag_level = vec![0usize; n];
        for i in 0..last_idx {
            if !live[i] || already_hoisted[i] {
                continue;
            }
            let mut lvl = 0usize;
            for pk in &topo[i].parents {
                if let Some(&pi) = key_to_idx.get(pk) {
                    if already_hoisted[pi] {
                        continue;
                    }
                    let ci = canon_idx[pi];
                    if ci < i {
                        lvl = lvl.max(dag_level[ci] + 1);
                    }
                }
            }
            dag_level[i] = lvl;
            visit_order.push(i);
        }
        // Within each antichain level, place hot direct cuts first so subsequent bundled
        // lemmas stay contiguous and pack cleanly per `Cut`.
        visit_order.sort_unstable_by_key(|&i| (dag_level[i], !is_hot_direct[i], i));
        if live[last_idx] {
            visit_order.push(last_idx);
        }
    } else {
        for i in 0..n {
            if live[i] && (i == last_idx || !already_hoisted[i]) {
                visit_order.push(i);
            }
        }
    }

    let mut pending_cuts: Vec<(Vec<GroundClauseKey>, Option<BuiltProof<G>>, usize, usize)> =
        Vec::new();
    let mut pending_keys: BTreeSet<GroundClauseKey> = BTreeSet::new();

    macro_rules! flush_pending_cuts {
        () => {
            if !pending_cuts.is_empty() {
                pending_cuts.sort_by(|a, b| b.3.cmp(&a.3));
                let (bundle_pf, bundle_d, paths) = build_and_bundle(&mut pending_cuts, rec)?;
                let cut_depth = 2 * cuts.len() + 1 + bundle_d;
                max_total_depth = max_total_depth.max(cut_depth);
                if cuts.len() + 1 >= 900 || outer_depth.saturating_add(max_total_depth) > 1980 {
                    return Err(ReconstructError::ProofNodeLimitExceeded);
                }
                let stmt = bundle_pf.statement().clone();
                cur_state.ctx = cur_state.ctx.extend_hypothesis(stmt.clone());
                let level = cur_state.added_hyps;
                cur_state.added_hyps += 1;
                for (keys, mut proj) in paths {
                    proj.reverse();
                    let lref = LemmaRef { level, proj };
                    for k in keys {
                        lemma_level.insert(k, lref.clone());
                    }
                }
                cuts.push((stmt, bundle_pf));
                pending_cuts.clear();
                pending_keys.clear();
            }
        };
    }

    // Share ONE memoized `CanonEnv` across the entire DAG loop (`opened_binders` and
    // `sk_level` are invariant across all steps here!), eliminating redundant re-expansion
    // of `Arc`-shared `FoTerm` subtrees on giant proofs.
    let shared_env = base_state.canon_env(table);

    // Cross-branch assumption-free hoisting for AVATAR proofs (`AvatarExport` & ground-only
    // `AvatarSplit`): when `>= 2` live AVATAR branch proofs share identical unconditional
    // ground derivations, reconstruct & hoist up to `128` hottest shared lemmas ONCE into
    // `cur_state.hoisted_lemmas` (Huffman-bundled when `> 24` to keep depth tiny!) so every
    // branch reuses them in a 1-node `UseHyp` instead of rebuilding 100-step cones 20×!
    if avatar_assumes.is_empty() && avatar_comp_assumes.is_empty() {
        let mut branch_roots: Vec<ClauseId> = Vec::new();
        for (idx, node) in topo.iter().enumerate() {
            if !live[idx] || (idx < last_idx && already_hoisted[idx]) {
                continue;
            }
            match &arena.get(node.cid).origin {
                StepOrigin::AvatarExport { inner, .. } => branch_roots.push(*inner),
                StepOrigin::AvatarSplit { parent, parts, .. }
                    if parts.iter().all(|p| matches!(p, SplitPart::Ground { .. })) =>
                {
                    branch_roots.push(*parent);
                }
                _ => {}
            }
        }
        if branch_roots.len() >= 2 {
            const MAX_CROSS_BRANCH_SCAN: usize = 48_000;
            const MAX_CROSS_BRANCH_HOIST: usize = 128;
            const MAX_HOIST_CLOSURE: usize = 512;
            let mut total_scanned = 0usize;
            let mut branch_hits_by_lits: BTreeMap<Vec<FoLit>, usize> = BTreeMap::new();
            let mut rep_key_by_lits: BTreeMap<Vec<FoLit>, GroundClauseKey> = BTreeMap::new();
            let mut pool_nodes: BTreeMap<GroundClauseKey, GroundDagNode> = BTreeMap::new();
            let empty_subst = FoSubst::new();

            for &root_cid in &branch_roots {
                if total_scanned >= MAX_CROSS_BRANCH_SCAN {
                    break;
                }
                let mut b_visited = BTreeSet::new();
                let mut b_topo = Vec::new();
                let mut b_scan = SkolemScan::default();
                if collect_refutation_topo_and_skolems(
                    root_cid,
                    &empty_subst,
                    arena,
                    table,
                    &mut b_visited,
                    &mut b_topo,
                    &mut b_scan,
                )
                .is_err()
                {
                    continue;
                }
                total_scanned = total_scanned.saturating_add(b_topo.len());
                if !b_scan
                    .skolems
                    .iter()
                    .all(|sk| cur_state.sk_level.contains_key(sk))
                {
                    continue;
                }
                let bn = b_topo.len();
                let mut b_key_to_idx: BTreeMap<&GroundClauseKey, usize> = BTreeMap::new();
                for (j, bnode) in b_topo.iter().enumerate() {
                    b_key_to_idx.insert(&bnode.key, j);
                }
                let mut dep_assume = vec![false; bn];
                for (j, bnode) in b_topo.iter().enumerate() {
                    let orig = &arena.get(bnode.cid).origin;
                    let self_dep = bnode.g_lits.is_empty()
                        || arena.sat_clauses.contains_key(&bnode.cid)
                        || matches!(
                            orig,
                            StepOrigin::AvatarAssume
                                | StepOrigin::AvatarAssumeComp { .. }
                                | StepOrigin::AvatarExport { .. }
                                | StepOrigin::AvatarSplit { .. }
                                | StepOrigin::LiftGuardAssume { .. }
                                | StepOrigin::SatChain { .. }
                        );
                    if self_dep
                        || bnode
                            .parents
                            .iter()
                            .any(|pk| b_key_to_idx.get(pk).is_none_or(|&pi| dep_assume[pi]))
                    {
                        dep_assume[j] = true;
                    }
                }
                let mut seen_in_branch: BTreeSet<Vec<FoLit>> = BTreeSet::new();
                for (j, bnode) in b_topo.into_iter().enumerate() {
                    if dep_assume[j] || lemma_by_lits.contains_key(&bnode.g_lits) {
                        continue;
                    }
                    if seen_in_branch.insert(bnode.g_lits.clone()) {
                        *branch_hits_by_lits.entry(bnode.g_lits.clone()).or_insert(0) += 1;
                    }
                    let key = bnode.key.clone();
                    rep_key_by_lits
                        .entry(bnode.g_lits.clone())
                        .or_insert_with(|| key.clone());
                    pool_nodes.entry(key).or_insert(bnode);
                }
            }

            let mut shared_cands: Vec<(usize, GroundClauseKey)> = Vec::new();
            for (glits, hits) in &branch_hits_by_lits {
                if *hits < 2 {
                    continue;
                }
                let Some(rep_key) = rep_key_by_lits.get(glits) else {
                    continue;
                };
                let Some(node) = pool_nodes.get(rep_key) else {
                    continue;
                };
                // Skip bare 1-step `CnfStep::Leaf` premises (1 `UsePremise` == 1 `UseHyp`, zero saving).
                let is_trivial_leaf = matches!(
                    &arena.get(node.cid).origin,
                    StepOrigin::Input(m) if matches!(m.step.as_ref(), CnfStep::Leaf)
                );
                if is_trivial_leaf {
                    continue;
                }
                let weight = if matches!(&arena.get(node.cid).origin, StepOrigin::Input(_)) {
                    2
                } else {
                    4
                };
                shared_cands.push((hits.saturating_sub(1).saturating_mul(weight), rep_key.clone()));
            }
            shared_cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            shared_cands.truncate(MAX_CROSS_BRANCH_HOIST);

            if !shared_cands.is_empty() {
                let target_set: BTreeSet<GroundClauseKey> =
                    shared_cands.iter().map(|(_, k)| k.clone()).collect();
                let mut closure_seen: BTreeSet<GroundClauseKey> = BTreeSet::new();
                let mut hoist_keys: Vec<GroundClauseKey> = Vec::new();
                fn collect_closure(
                    k: &GroundClauseKey,
                    pool: &BTreeMap<GroundClauseKey, GroundDagNode>,
                    already: &BTreeMap<Vec<FoLit>, LemmaRef>,
                    seen: &mut BTreeSet<GroundClauseKey>,
                    out: &mut Vec<GroundClauseKey>,
                    cap: usize,
                ) -> bool {
                    if out.len() >= cap {
                        return false;
                    }
                    if seen.contains(k) || already.contains_key(&k.1) {
                        return true;
                    }
                    let Some(node) = pool.get(k) else {
                        return false;
                    };
                    for pk in &node.parents {
                        if !collect_closure(pk, pool, already, seen, out, cap) {
                            return false;
                        }
                    }
                    if seen.insert(k.clone()) {
                        out.push(k.clone());
                    }
                    true
                }
                for (_, tk) in &shared_cands {
                    if hoist_keys.len() >= MAX_HOIST_CLOSURE {
                        break;
                    }
                    let mut tmp_seen = closure_seen.clone();
                    let mut tmp_out = hoist_keys.clone();
                    if collect_closure(
                        tk,
                        &pool_nodes,
                        &lemma_by_lits,
                        &mut tmp_seen,
                        &mut tmp_out,
                        MAX_HOIST_CLOSURE,
                    ) {
                        closure_seen = tmp_seen;
                        hoist_keys = tmp_out;
                    }
                }
                if !hoist_keys.is_empty() {
                    let mut h_uses: BTreeMap<GroundClauseKey, usize> = BTreeMap::new();
                    for hk in &hoist_keys {
                        if let Some(hnode) = pool_nodes.get(hk) {
                            for pk in &hnode.parents {
                                *h_uses.entry(pk.clone()).or_insert(0) += 1;
                            }
                        }
                    }
                    let mut h_inlined: BTreeMap<GroundClauseKey, (usize, usize, BuiltProof<G>)> =
                        BTreeMap::new();
                    let mut h_pending: Vec<(
                        Vec<GroundClauseKey>,
                        Option<BuiltProof<G>>,
                        usize,
                        usize,
                    )> = Vec::new();
                    let mut h_pending_keys: BTreeSet<GroundClauseKey> = BTreeSet::new();
                    let bundle_hoist = target_set.len() > 24;
                    let hoist_bundle_sz = if bundle_hoist { 8 } else { 1 };
                    let empty_a: HashMap<(bool, FoAtom), (usize, FoLit)> = HashMap::new();
                    let empty_ca: HashMap<u32, usize> = HashMap::new();

                    macro_rules! flush_hoist_pending {
                        () => {
                            if !h_pending.is_empty() {
                                if cuts.len() + 1 >= 860
                                    || outer_depth.saturating_add(2 * cuts.len() + 1) > 1860
                                {
                                    h_pending.clear();
                                    h_pending_keys.clear();
                                    break;
                                }
                                h_pending.sort_by(|a, b| b.3.cmp(&a.3));
                                let (bundle_pf, bundle_d, paths) =
                                    build_and_bundle(&mut h_pending, rec)?;
                                let cut_depth = 2 * cuts.len() + 1 + bundle_d;
                                if outer_depth.saturating_add(cut_depth) > 1860 {
                                    h_pending.clear();
                                    h_pending_keys.clear();
                                    break;
                                }
                                max_total_depth = max_total_depth.max(cut_depth);
                                let stmt = bundle_pf.statement().clone();
                                cur_state.ctx = cur_state.ctx.extend_hypothesis(stmt.clone());
                                let level = cur_state.added_hyps;
                                cur_state.added_hyps += 1;
                                for (keys, mut proj) in paths {
                                    proj.reverse();
                                    let lref = LemmaRef { level, proj };
                                    for k in keys {
                                        lemma_by_lits
                                            .entry(k.1.clone())
                                            .or_insert_with(|| lref.clone());
                                        lemma_level.insert(k.clone(), lref.clone());
                                        cur_state.hoisted_lemmas.insert(k, lref.clone());
                                    }
                                }
                                cuts.push((stmt, bundle_pf));
                                h_pending.clear();
                                h_pending_keys.clear();
                            }
                        };
                    }

                    for hk in &hoist_keys {
                        let Some(hnode) = pool_nodes.get(hk) else {
                            continue;
                        };
                        if let Some(existing) = lemma_by_lits.get(&hnode.g_lits).cloned() {
                            lemma_level.insert(hnode.key.clone(), existing.clone());
                            cur_state.hoisted_lemmas.insert(hnode.key.clone(), existing);
                            continue;
                        }
                        if !h_pending_keys.is_empty()
                            && hnode.parents.iter().any(|pk| h_pending_keys.contains(pk))
                        {
                            flush_hoist_pending!();
                        }
                        if cuts.len() >= 820
                            || outer_depth.saturating_add(2 * cuts.len()) > 1700
                            || rec.proof_nodes().saturating_add(2 * cuts.len()) > 260_000
                        {
                            break;
                        }
                        let Ok((pf, est_d)) = reconstruct_step(
                            hnode,
                            arena,
                            &cur_state,
                            &shared_env,
                            outer_depth.saturating_add(2 * cuts.len()),
                            &lemma_level,
                            &hoisted_spines,
                            &empty_a,
                            &empty_ca,
                            &mut h_inlined,
                            table,
                            rec,
                        ) else {
                            continue;
                        };
                        let is_tgt = target_set.contains(hk);
                        let local_u = h_uses.get(hk).copied().unwrap_or(0);
                        if !is_tgt && local_u == 1 && est_d <= 28 {
                            h_inlined.insert(hnode.key.clone(), (cur_state.added_hyps, est_d, pf));
                        } else if is_tgt || local_u > 0 {
                            let weight = branch_hits_by_lits
                                .get(&hnode.g_lits)
                                .copied()
                                .unwrap_or(1)
                                .saturating_add(local_u);
                            h_pending_keys.insert(hnode.key.clone());
                            h_pending.push((vec![hnode.key.clone()], Some(pf), est_d, weight));
                            if h_pending.len() >= hoist_bundle_sz {
                                flush_hoist_pending!();
                            }
                        }
                    }
                    // Final flush (using loop-free block so macro's `break` isn't outside loop).
                    if !h_pending.is_empty()
                        && cuts.len() + 1 < 860
                        && outer_depth.saturating_add(2 * cuts.len()) < 1800
                    {
                        h_pending.sort_by(|a, b| b.3.cmp(&a.3));
                        let (bundle_pf, bundle_d, paths) =
                            build_and_bundle(&mut h_pending, rec)?;
                        let cut_depth = 2 * cuts.len() + 1 + bundle_d;
                        if outer_depth.saturating_add(cut_depth) <= 1860 {
                            max_total_depth = max_total_depth.max(cut_depth);
                            let stmt = bundle_pf.statement().clone();
                            cur_state.ctx = cur_state.ctx.extend_hypothesis(stmt.clone());
                            let level = cur_state.added_hyps;
                            cur_state.added_hyps += 1;
                            for (keys, mut proj) in paths {
                                proj.reverse();
                                let lref = LemmaRef { level, proj };
                                for k in keys {
                                    lemma_by_lits
                                        .entry(k.1.clone())
                                        .or_insert_with(|| lref.clone());
                                    lemma_level.insert(k.clone(), lref.clone());
                                    cur_state.hoisted_lemmas.insert(k, lref.clone());
                                }
                            }
                            cuts.push((stmt, bundle_pf));
                        }
                    }
                    // Mark any outer DAG node whose `g_lits` is now cross-branch hoisted so
                    // `visit_order` skips reconstructing it a second time!
                    for (i, node) in topo.iter().enumerate() {
                        if i < last_idx && !already_hoisted[i] && !node.g_lits.is_empty() {
                            if let Some(lref) = lemma_by_lits.get(&node.g_lits) {
                                already_hoisted[i] = true;
                                lemma_level.insert(node.key.clone(), lref.clone());
                            }
                        }
                    }
                }
            }
        }
    }

    // Pre-scan flipped ground disequalities `¬(l = r)` needed `>= 2` times from `¬(r = l)`
    // across `DirectGuardStrip` and `UnitCut` steps (e.g. Ramsey/Herbrand distinctness guards):
    // hoisting each reused flipped orientation ONCE as a direct `Cut` replaces repeated
    // 5-node `prove_flipped_neg_eq` proofs with a single 1-node `UseHyp`.
    const MAX_HOISTED_FLIPPED_DISEQS: usize = 128;
    let mut flipped_diseq_uses: BTreeMap<(FoTerm, FoTerm), usize> = BTreeMap::new();
    let mut hoisted_flipped_cnt = 0usize;
    if avatar_assumes.is_empty() && avatar_comp_assumes.is_empty() && n >= 4 {
        for (idx, node) in topo.iter().enumerate() {
            if !live[idx] || (idx < last_idx && already_hoisted[idx]) {
                continue;
            }
            match &arena.get(node.cid).origin {
                StepOrigin::DirectGuardStrip {
                    parent,
                    subst,
                    guard_units,
                } => {
                    let cl_p = arena.get(*parent);
                    if let StepOrigin::UniversalLift {
                        vars, guard_count, ..
                    } = &cl_p.origin
                    {
                        if *guard_count > 0 && guard_units.len() == *guard_count {
                            let mut composed = FoSubst::new();
                            for &v in vars {
                                let raw_t = subst.apply_term(&FoTerm::Var(v));
                                composed.bind(v, ground_term(&raw_t, &node.ground_subst, table));
                            }
                            for (gi, &u_cid) in guard_units.iter().enumerate() {
                                let g_guard = ground_lit(&cl_p.lits[gi], &composed, table);
                                let u_cl = arena.get(u_cid);
                                if u_cl.lits.len() != 1 {
                                    continue;
                                }
                                let u_lit = ground_lit(&u_cl.lits[0], &node.ground_subst, table);
                                if g_guard.positive
                                    && !u_lit.positive
                                    && u_lit.atom != g_guard.atom
                                    && u_lit.atom.eq_mod_symm(&g_guard.atom)
                                {
                                    if let FoAtom::Eq(gl, gr) = g_guard.atom {
                                        *flipped_diseq_uses.entry((gl, gr)).or_insert(0) += 1;
                                    }
                                }
                            }
                        }
                    }
                }
                StepOrigin::UnitCut { parent, cuts: ucuts }
                    if ucuts.iter().any(|c| c.3) =>
                {
                    let p_clause = arena.get(*parent);
                    let p_step = match &p_clause.origin {
                        StepOrigin::Input(m) => Some(m.step.as_ref()),
                        _ => None,
                    };
                    let g_parent = lift_ground_subst(
                        &p_clause.lits,
                        p_step,
                        0,
                        &FoSubst::new(),
                        &node.ground_subst,
                        table,
                    );
                    for &(lit_idx, _, _, eq_flipped, _) in ucuts {
                        if !eq_flipped {
                            continue;
                        }
                        if let Some(raw_l) = p_clause.lits.get(lit_idx) {
                            let p_lit = ground_lit(raw_l, &g_parent, table);
                            if p_lit.positive {
                                if let FoAtom::Eq(pl, pr) = p_lit.atom {
                                    *flipped_diseq_uses.entry((pl, pr)).or_insert(0) += 1;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        flipped_diseq_uses.retain(|_, cnt| *cnt >= 2);
        if flipped_diseq_uses.len() > MAX_HOISTED_FLIPPED_DISEQS {
            let mut ranked: Vec<((FoTerm, FoTerm), usize)> =
                flipped_diseq_uses.into_iter().collect();
            ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            ranked.truncate(MAX_HOISTED_FLIPPED_DISEQS);
            flipped_diseq_uses = ranked.into_iter().collect();
        }
        // Hoist any flipped disequalities whose unflipped unit is already hoisted in `lemma_by_lits`.
        for ((gl, gr), _) in &flipped_diseq_uses {
            if hoisted_flipped_cnt >= MAX_HOISTED_FLIPPED_DISEQS
                || cuts.len() + 2 >= 760
                || outer_depth.saturating_add(2 * cuts.len() + 12) > 1580
            {
                break;
            }
            if cur_state
                .flipped_diseq_lemmas
                .contains_key(&(gl.clone(), gr.clone()))
            {
                continue;
            }
            let unflipped_lits = vec![FoLit {
                positive: false,
                atom: FoAtom::Eq(gr.clone(), gl.clone()),
            }];
            if let Some(u_lref) = lemma_by_lits.get(&unflipped_lits).cloned() {
                if let Ok((u_pf, u_d)) =
                    lookup_lemma_ref(&u_lref, &cur_state, 0, &cur_state.ctx, rec)
                {
                    let expected_pos = FoLit {
                        positive: true,
                        atom: FoAtom::Eq(gl.clone(), gr.clone()),
                    };
                    if let Ok(flip_pf) =
                        prove_flipped_neg_eq(&cur_state.ctx, &expected_pos, u_pf, &shared_env, rec)
                    {
                        let cut_depth = 2 * cuts.len() + 1 + u_d + 4;
                        if outer_depth.saturating_add(cut_depth) <= 1780 {
                            max_total_depth = max_total_depth.max(cut_depth);
                            let stmt = flip_pf.statement().clone();
                            cur_state.ctx = cur_state.ctx.extend_hypothesis(stmt.clone());
                            let level = cur_state.added_hyps;
                            cur_state.added_hyps += 1;
                            cur_state
                                .flipped_diseq_lemmas
                                .insert((gl.clone(), gr.clone()), LemmaRef::direct(level));
                            cuts.push((stmt, flip_pf));
                            hoisted_flipped_cnt += 1;
                        }
                    }
                }
            }
        }
    }

    for idx in visit_order {
        if idx < last_idx && already_hoisted[idx] {
            continue;
        }
        let node = &topo[idx];
        if !pending_keys.is_empty() && node.parents.iter().any(|pk| pending_keys.contains(pk)) {
            flush_pending_cuts!();
        }
        let (pf, est_d) = reconstruct_step(
            node,
            arena,
            &cur_state,
            &shared_env,
            outer_depth.saturating_add(2 * cuts.len()),
            &lemma_level,
            &hoisted_spines,
            avatar_assumes,
            avatar_comp_assumes,
            &mut inlined,
            table,
            rec,
        )?;
        if rec.proof_nodes().saturating_add(2 * cuts.len()) > 310_000 {
            return Err(ReconstructError::ProofNodeLimitExceeded);
        }
        if idx == last_idx || (node.g_lits.is_empty() && !arena.sat_clauses.contains_key(&node.cid)) {
            let total_d = 2 * cuts.len() + est_d;
            max_total_depth = max_total_depth.max(total_d);
            if outer_depth.saturating_add(max_total_depth) > 1980 {
                return Err(ReconstructError::ProofNodeLimitExceeded);
            }
            final_pf = Some((pf, max_total_depth));
            break;
        }
        let uses = use_count[idx];
        // Monotonic inlining cap balances `weaken_hypotheses` work against kernel depth 2048.
        // Scale up on large refutation DAGs (`n > 400`), clamped by remaining cut + outer depth slack.
        let inline_cap = if n > 900 {
            96
        } else if n > 400 {
            52
        } else if n > 200 {
            28
        } else if n > 80 {
            20
        } else {
            18
        };
        let depth_slack = 1920usize.saturating_sub(outer_depth.saturating_add(2 * cuts.len()));
        let eff_cap = inline_cap.min(depth_slack / 3);
        if uses == 1 && !has_alias[idx] && est_d <= eff_cap {
            inlined.insert(node.key.clone(), (cur_state.added_hyps, est_d, pf));
        } else if uses > 0 {
            let needs_flipped_hoist = if hoisted_flipped_cnt < MAX_HOISTED_FLIPPED_DISEQS
                && cuts.len() + 2 < 760
                && outer_depth.saturating_add(2 * cuts.len() + 12) <= 1580
                && node.g_lits.len() == 1
                && !node.g_lits[0].positive
            {
                if let FoAtom::Eq(ul, ur) = &node.g_lits[0].atom {
                    let fk = (ur.clone(), ul.clone());
                    if flipped_diseq_uses.contains_key(&fk)
                        && !cur_state.flipped_diseq_lemmas.contains_key(&fk)
                    {
                        Some(fk)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
            let emit_direct = needs_flipped_hoist.is_some()
                || !batch_cuts
                || (is_hot_direct[idx] && direct_cuts_emitted < direct_cut_cap);
            if !emit_direct {
                let mut keys = Vec::with_capacity(1 + alias_keys[idx].len());
                keys.push(node.key.clone());
                keys.extend(alias_keys[idx].iter().cloned());
                for k in &keys {
                    pending_keys.insert(k.clone());
                }
                pending_cuts.push((keys, Some(pf), est_d, uses));
                if pending_cuts.len() >= max_bundle_size {
                    flush_pending_cuts!();
                }
            } else {
                if batch_cuts && needs_flipped_hoist.is_none() {
                    direct_cuts_emitted += 1;
                }
                // Flush any pending bundle before extending `cur_state.ctx` so bundled
                // proofs always match the hypothesis stack in which they were built.
                let pf = if !pending_cuts.is_empty() {
                    flush_pending_cuts!();
                    pf.weaken_hypotheses(1)
                } else {
                    pf
                };
                let cut_depth = 2 * cuts.len() + 1 + est_d;
                max_total_depth = max_total_depth.max(cut_depth);
                if cuts.len() + 1 >= 900 || outer_depth.saturating_add(max_total_depth) > 1980 {
                    return Err(ReconstructError::ProofNodeLimitExceeded);
                }
                let stmt = pf.statement().clone();
                cur_state.ctx = cur_state.ctx.extend_hypothesis(stmt.clone());
                let level = cur_state.added_hyps;
                cur_state.added_hyps += 1;
                let lref = LemmaRef::direct(level);
                lemma_level.insert(node.key.clone(), lref.clone());
                for ak in &alias_keys[idx] {
                    lemma_level.insert(ak.clone(), lref.clone());
                }
                cuts.push((stmt, pf));
                if let Some((gl, gr)) = needs_flipped_hoist {
                    if let Ok(u0) = rec.use_hypothesis_in(&cur_state.ctx, 0) {
                        let expected_pos = FoLit {
                            positive: true,
                            atom: FoAtom::Eq(gl.clone(), gr.clone()),
                        };
                        if let Ok(flip_pf) = prove_flipped_neg_eq(
                            &cur_state.ctx,
                            &expected_pos,
                            u0,
                            &shared_env,
                            rec,
                        ) {
                            let flip_depth = 2 * cuts.len() + 1 + 5;
                            if cuts.len() + 1 < 860 && outer_depth.saturating_add(flip_depth) <= 1860
                            {
                                max_total_depth = max_total_depth.max(flip_depth);
                                let f_stmt = flip_pf.statement().clone();
                                cur_state.ctx = cur_state.ctx.extend_hypothesis(f_stmt.clone());
                                let f_level = cur_state.added_hyps;
                                cur_state.added_hyps += 1;
                                cur_state
                                    .flipped_diseq_lemmas
                                    .insert((gl, gr), LemmaRef::direct(f_level));
                                cuts.push((f_stmt, flip_pf));
                                hoisted_flipped_cnt += 1;
                            }
                        }
                    }
                }
            }
        }
    }

    let (mut cur_pf, total_depth) = final_pf.ok_or(ReconstructError::CoreCheck)?;
    for (stmt, pf_k) in cuts.into_iter().rev() {
        let imp = rec.prove_imp_intro(stmt, cur_pf)?;
        cur_pf = rec.prove_imp_elim(imp, pf_k)?;
    }
    Ok((cur_pf, total_depth))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reconstruct::ProofReconstructor;
    use felix_core::{checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
    use felix_kernel::ProofContext;

    #[test]
    fn balanced_and_bundle_projects_every_lemma_in_logarithmic_depth() {
        let foundation = checked_foundation().expect("foundation");
        let gt = GlobalTyping::from_lookup(|_| Some(CoreType::Prop));
        let mut ctx = ProofContext::root(foundation, gt);
        let mut stmts = Vec::new();
        for i in 1..=17u32 {
            let sc = ctx
                .scoped_term(&CanonicalTerm::Global(i))
                .expect("prop global");
            ctx = ctx.extend_hypothesis(sc.clone());
            stmts.push(sc);
        }
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 10_000);
        let mut items: Vec<(Vec<GroundClauseKey>, Option<BuiltProof<u32>>, usize, usize)> = (0..17usize)
            .map(|i| {
                let hyp_ix = 16 - i;
                let pf = rec.use_hypothesis_in(&ctx, hyp_ix).expect("hyp");
                (vec![(ClauseId(i as u32), Vec::new())], Some(pf), 1, 1)
            })
            .collect();
        let (bundle_pf, bundle_d, paths) =
            build_and_bundle(&mut items, &mut rec).expect("bundle builds");
        // 17 items => ceil(log2(17)) = 5, plus leaf depth 1 = 6 (vs 34 for sequential cuts!).
        assert!(bundle_d <= 6, "expected logarithmic bundle depth, got {bundle_d}");
        assert_eq!(paths.len(), 17);
        for (keys, mut proj) in paths {
            let idx = keys[0].0 .0 as usize;
            proj.reverse();
            assert!(proj.len() <= 5);
            let mut cur = bundle_pf.clone();
            for go_right in proj {
                cur = if go_right {
                    rec.prove_and_right(cur).expect("and_right")
                } else {
                    rec.prove_and_left(cur).expect("and_left")
                };
            }
            assert_eq!(cur.statement().term(), stmts[idx].term());
        }
    }

    #[test]
    fn flipped_diseq_hoisting_reuses_single_cut_across_multiple_unit_cuts_and_replays() {
        use crate::engines::superposition::cnf::{CnfStep, InputClauseMeta, InputSource};
        use crate::engines::superposition::reconstruct_clausal::reconstruct_refutation_in_ctx;
        use crate::engines::superposition::term::{FoAtom, FoLit, FoSubst, FoTerm, SymTable};
        use std::sync::Arc;

        let foundation = checked_foundation().expect("foundation");
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let gt = GlobalTyping::from_lookup(move |g| match g {
            1 | 2 => Some(CoreType::Set),   // a, b
            3 => Some(s2p.clone()),         // P : Set -> Prop
            _ => None,
        });
        let ctx0 = ProofContext::root(foundation, gt);
        let ga = CanonicalTerm::Global(1u32);
        let gb = CanonicalTerm::Global(2u32);
        let gp_a = CanonicalTerm::app(CanonicalTerm::Global(3u32), ga.clone());
        let eq_ab = CanonicalTerm::Eq(CoreType::Set, Arc::new(ga.clone()), Arc::new(gb.clone()));
        let eq_ba = CanonicalTerm::Eq(CoreType::Set, Arc::new(gb.clone()), Arc::new(ga.clone()));

        // Hypotheses:
        // H0: ¬(b = a)
        // H1: (a = b) ∨ P(a)
        // H2: (a = b) ∨ ¬P(a)
        let h0_t = CanonicalTerm::not(eq_ba);
        let h1_t = CanonicalTerm::or(eq_ab.clone(), gp_a.clone());
        let h2_t = CanonicalTerm::or(eq_ab, CanonicalTerm::not(gp_a));
        let h0_sc = ctx0.scoped_term(&h0_t).unwrap();
        let ctx1 = ctx0.extend_hypothesis(h0_sc);
        let h1_sc = ctx1.scoped_term(&h1_t).unwrap();
        let ctx2 = ctx1.extend_hypothesis(h1_sc);
        let h2_sc = ctx2.scoped_term(&h2_t).unwrap();
        let ctx = ctx2.extend_hypothesis(h2_sc);

        let mut table: SymTable<u32> = SymTable::new();
        let sa = table.intern(ga, 0);
        let sb = table.intern(gb, 0);
        let sp = table.intern(CanonicalTerm::Global(3u32), 1);

        let ta = FoTerm::constant(sa);
        let tb = FoTerm::constant(sb);
        let lit_neq_ba = FoLit {
            positive: false,
            atom: FoAtom::Eq(tb.clone(), ta.clone()),
        };
        let lit_eq_ab = FoLit {
            positive: true,
            atom: FoAtom::Eq(ta.clone(), tb.clone()),
        };
        let lit_pa = FoLit {
            positive: true,
            atom: FoAtom::pred(sp, [ta.clone()]),
        };
        let lit_npa = FoLit {
            positive: false,
            atom: FoAtom::pred(sp, [ta]),
        };

        let mut arena = ClauseArena::new();
        let mk_input = |hyp_ix: usize, step: CnfStep| {
            StepOrigin::Input(InputClauseMeta {
                source: InputSource::Hyp(hyp_ix),
                root_source: InputSource::Hyp(hyp_ix),
                step: Arc::new(step),
                is_conjecture: false,
            })
        };
        let not_leaf = CnfStep::Not(Arc::new(CnfStep::Leaf));
        // In `ctx`: hyp_ix 2 = H0 (¬(b=a)), hyp_ix 1 = H1 (a=b ∨ P(a)), hyp_ix 0 = H2 (a=b ∨ ¬P(a)).
        let c_neq_ba = arena.alloc(vec![lit_neq_ba], mk_input(2, not_leaf.clone()), 0, 0);
        let c_h1 = arena.alloc(
            vec![lit_eq_ab.clone(), lit_pa.clone()],
            mk_input(1, CnfStep::OrRefute(Arc::new(CnfStep::Leaf), Arc::new(CnfStep::Leaf))),
            0,
            0,
        );
        let c_h2 = arena.alloc(
            vec![lit_eq_ab, lit_npa.clone()],
            mk_input(0, CnfStep::OrRefute(Arc::new(CnfStep::Leaf), Arc::new(not_leaf))),
            0,
            0,
        );
        // Strip `(a = b)` from BOTH H1 and H2 using flipped `¬(b = a)` via `UnitCut` (`eq_flipped = true`).
        let c_pa = arena.alloc(
            vec![lit_pa],
            StepOrigin::UnitCut {
                parent: c_h1,
                cuts: vec![(0, c_neq_ba, 0, true, FoSubst::new())],
            },
            0,
            1,
        );
        let c_npa = arena.alloc(
            vec![lit_npa],
            StepOrigin::UnitCut {
                parent: c_h2,
                cuts: vec![(0, c_neq_ba, 0, true, FoSubst::new())],
            },
            0,
            1,
        );
        let c_empty = arena.alloc(
            Vec::new(),
            StepOrigin::Resolution {
                c1: c_pa,
                lit1: 0,
                c2: c_npa,
                lit2: 0,
                c2_offset: 0,
                eq_flipped: false,
                mgu: FoSubst::new(),
            },
            0,
            1,
        );

        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 4_096);
        let mut budget = crate::engines::BudgetTracker::new(crate::SolverBudget::default());
        let pf = reconstruct_refutation_in_ctx(c_empty, &arena, &ctx, &table, &mut rec, &mut budget)
            .expect("flipped disequality hoisted UnitCut refutation must reconstruct");
        let stmt = felix_kernel::replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .expect("kernel replay must accept flipped-diseq hoisted refutation");
        assert_eq!(stmt.term(), &CanonicalTerm::Falsum);
    }
}
