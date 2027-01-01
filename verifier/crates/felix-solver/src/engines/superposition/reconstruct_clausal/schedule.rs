//! Compute the earliest binder depth where each ground proof can be hoisted.

use super::dag::{GroundClauseKey, GroundDagNode};
use super::ground::ground_term;
use super::topology::{collect_refutation_topo_and_skolems, SkolemScan};
use crate::engines::superposition::calculus::{ClauseArena, StepOrigin};
use crate::engines::superposition::cnf::CnfStep;
use crate::engines::superposition::term::{ClauseId, FoAtom, FoSubst, FoTerm, SymTable};
use crate::reconstruct::ReconstructError;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct GroundPlan {
    pub(super) topo: Vec<GroundDagNode>,
    pub(super) sorted_skolems: Vec<FoTerm>,
    pub(super) direct_peers_by_skolem: BTreeMap<FoTerm, Vec<FoTerm>>,
    pub(super) rewrite_pairs: BTreeSet<(FoTerm, FoTerm)>,
    pub(super) ready_at: Vec<usize>,
    pub(super) used_lifts: Vec<ClauseId>,
}

impl GroundPlan {
    pub(super) fn collect<G: Clone + Ord>(
        empty_clause: ClauseId,
        arena: &ClauseArena,
        table: &SymTable<G>,
    ) -> Result<Self, ReconstructError> {
        // 1. Single-pass topological walk of reachable refutation DAG: collects both the
        //    ground DAG nodes AND all Skolem terms & cross-Skolem rewrites (capped at `MAX_TOPO_NODES`).
        let mut visited: BTreeSet<GroundClauseKey> = BTreeSet::new();
        let mut topo: Vec<GroundDagNode> = Vec::new();
        let mut scan = SkolemScan::default();
        collect_refutation_topo_and_skolems(
            empty_clause,
            &FoSubst::new(),
            arena,
            table,
            &mut visited,
            &mut topo,
            &mut scan,
        )?;

        // 1b. Promote `AvatarExport` Skolems shared across `>= 2` branches (or connected via
        //     `rewrite_pairs` to a root Skolem) to root `scan.skolems` so cross-branch hoisting
        //     and shared root Drinker binders remain intact; Skolems strictly local to a single
        //     `AvatarExport` stay branch-local and open inside `avatar_export` with `assumed` in scope.
        if !scan.avatar_export_skolems.is_empty() {
            let mut branch_counts: BTreeMap<FoTerm, usize> = BTreeMap::new();
            for (b_sks, _) in &scan.avatar_export_skolems {
                for sk in b_sks {
                    *branch_counts.entry(sk.clone()).or_insert(0) += 1;
                }
            }
            for (sk, cnt) in branch_counts {
                if cnt >= 2 {
                    scan.skolems.insert(sk);
                }
            }
            // Fixpoint: any branch Skolem sharing a `rewrite_pairs` edge with a root Skolem,
            // AND any Skolem subterm inside a root Skolem, is promoted to root so branch-local
            // Skolems and rewrite components remain 100% disjoint from root Skolems.
            fn insert_skolem_subterms<G: Clone + Ord>(
                t: &FoTerm,
                table: &SymTable<G>,
                out: &mut BTreeSet<FoTerm>,
            ) -> bool {
                let mut added = false;
                if let FoTerm::App(sym, args) = t {
                    if table.is_skolem(*sym) {
                        added |= out.insert(t.clone());
                    }
                    for a in args {
                        added |= insert_skolem_subterms(a, table, out);
                    }
                }
                added
            }
            let mut changed = true;
            while changed {
                changed = false;
                for (_, b_pairs) in &scan.avatar_export_skolems {
                    for (a, b) in b_pairs {
                        let a_root = scan.skolems.contains(a);
                        let b_root = scan.skolems.contains(b);
                        if a_root && !b_root {
                            changed |= insert_skolem_subterms(b, table, &mut scan.skolems);
                        } else if b_root && !a_root {
                            changed |= insert_skolem_subterms(a, table, &mut scan.skolems);
                        }
                    }
                }
                let snapshot: Vec<FoTerm> = scan.skolems.iter().cloned().collect();
                for sk in &snapshot {
                    changed |= insert_skolem_subterms(sk, table, &mut scan.skolems);
                }
            }
            for (_, b_pairs) in &scan.avatar_export_skolems {
                for (a, b) in b_pairs {
                    if scan.skolems.contains(a) && scan.skolems.contains(b) {
                        scan.rewrite_pairs.insert((a.clone(), b.clone()));
                    }
                }
            }
        }

        // 2. Topologically sort Skolem terms respecting strict subterm dependencies, breaking
        //    ties by descending rewrite-graph degree so star-graph centers open BEFORE their
        //    leaves (preventing `C(k, 2)` chordal fill-in cliques!).
        let mut sorted_skolems: Vec<FoTerm> = scan.skolems.into_iter().collect();
        sort_skolems_topo_by_degree(&mut sorted_skolems, &scan.rewrite_pairs);

        let direct_peers_by_skolem = build_direct_peers(&sorted_skolems, &scan.rewrite_pairs);

        let ready_at = compute_ready_at(&topo, &sorted_skolems, arena, table);
        let used_lifts: Vec<ClauseId> = scan.used_lifts.into_iter().collect();
        Ok(Self {
            topo,
            sorted_skolems,
            direct_peers_by_skolem,
            rewrite_pairs: scan.rewrite_pairs,
            ready_at,
            used_lifts,
        })
    }
}

pub(super) fn compute_ready_at<G: Clone + Ord>(
    topo: &[GroundDagNode],
    sorted_skolems: &[FoTerm],
    arena: &ClauseArena,
    table: &SymTable<G>,
) -> Vec<usize> {
    let mut sk_rank: BTreeMap<FoTerm, usize> = BTreeMap::new();
    for (pos, sk) in sorted_skolems.iter().enumerate() {
        sk_rank.insert(sk.clone(), pos + 1);
    }
    let unknown_rank = sorted_skolems.len() + 1;
    let mut ready_at: Vec<usize> = Vec::with_capacity(topo.len());
    let mut ready_by_key: BTreeMap<GroundClauseKey, usize> = BTreeMap::new();
    for node in topo {
        let mut req = if matches!(
            arena.get(node.cid).origin,
            StepOrigin::AvatarExport { .. } | StepOrigin::AvatarSplit { .. }
        ) {
            sorted_skolems.len()
        } else {
            0usize
        };
        for pk in &node.parents {
            if let Some(&pr) = ready_by_key.get(pk) {
                req = req.max(pr);
            }
        }
        for l in &node.g_lits {
            match &l.atom {
                FoAtom::Pred(_, args) => {
                    for a in args {
                        req = req.max(max_skolem_rank_in_term(a, table, &sk_rank, unknown_rank));
                    }
                }
                FoAtom::Eq(a, b) => {
                    req = req
                        .max(max_skolem_rank_in_term(a, table, &sk_rank, unknown_rank))
                        .max(max_skolem_rank_in_term(b, table, &sk_rank, unknown_rank));
                }
            }
        }
        for (_, t) in &node.ground_subst.bindings {
            req = req.max(max_skolem_rank_in_term(t, table, &sk_rank, unknown_rank));
        }
        if let StepOrigin::Input(meta) = &arena.get(node.cid).origin {
            req = req.max(max_skolem_rank_in_cnf_step(
                &meta.step,
                &node.ground_subst,
                table,
                &sk_rank,
                unknown_rank,
            ));
        }
        ready_at.push(req);
        ready_by_key.insert(node.key.clone(), req);
    }
    ready_at
}

fn max_skolem_rank_in_term<G: Clone + Ord>(
    term: &FoTerm,
    table: &SymTable<G>,
    sk_rank: &BTreeMap<FoTerm, usize>,
    unknown_rank: usize,
) -> usize {
    let mut best = if let Some(&r) = sk_rank.get(term) {
        r
    } else if matches!(term, FoTerm::App(sym, _) if table.is_skolem(*sym)) {
        unknown_rank
    } else {
        0
    };
    if let FoTerm::App(_, args) = term {
        for a in args {
            best = best.max(max_skolem_rank_in_term(a, table, sk_rank, unknown_rank));
        }
    }
    best
}

fn max_skolem_rank_in_cnf_step<G: Clone + Ord>(
    step: &CnfStep,
    ground_subst: &FoSubst,
    table: &SymTable<G>,
    sk_rank: &BTreeMap<FoTerm, usize>,
    unknown_rank: usize,
) -> usize {
    match step {
        CnfStep::Leaf | CnfStep::GeneralSplitComp { .. } => 0,
        CnfStep::GeneralSplitRem { parent_step, .. } => {
            max_skolem_rank_in_cnf_step(parent_step, ground_subst, table, sk_rank, unknown_rank)
        }
        CnfStep::Not(s)
        | CnfStep::BetaEtaConvert { inner: s, .. }
        | CnfStep::AndRefuteLeft(s)
        | CnfStep::AndRefuteRight(s)
        | CnfStep::OrProveLeft(s)
        | CnfStep::OrProveRight(s)
        | CnfStep::ImpProveByRefuteAnt(s)
        | CnfStep::ImpProveByProveConcl(s) => {
            max_skolem_rank_in_cnf_step(s, ground_subst, table, sk_rank, unknown_rank)
        }
        CnfStep::AndProve(a, b)
        | CnfStep::OrRefute(a, b)
        | CnfStep::ImpRefute(a, b)
        | CnfStep::IffRefuteFwd(a, b)
        | CnfStep::IffRefuteBwd(a, b)
        | CnfStep::IffProve { fwd: a, bwd: b } => {
            max_skolem_rank_in_cnf_step(a, ground_subst, table, sk_rank, unknown_rank).max(
                max_skolem_rank_in_cnf_step(b, ground_subst, table, sk_rank, unknown_rank),
            )
        }
        CnfStep::ForallRefute { var, inner } | CnfStep::ExistsProve { var, inner } => {
            let g = ground_term(&FoTerm::Var(*var), ground_subst, table);
            max_skolem_rank_in_term(&g, table, sk_rank, unknown_rank).max(
                max_skolem_rank_in_cnf_step(inner, ground_subst, table, sk_rank, unknown_rank),
            )
        }
        CnfStep::ForallRefuteTerm { term, inner } => {
            let g = ground_term(term, ground_subst, table);
            max_skolem_rank_in_term(&g, table, sk_rank, unknown_rank).max(
                max_skolem_rank_in_cnf_step(inner, ground_subst, table, sk_rank, unknown_rank),
            )
        }
        CnfStep::LambdaDefUnpack { vars, inner, .. } => {
            let mut best =
                max_skolem_rank_in_cnf_step(inner, ground_subst, table, sk_rank, unknown_rank);
            for &v in vars {
                let g = ground_term(&FoTerm::Var(v), ground_subst, table);
                best = best.max(max_skolem_rank_in_term(&g, table, sk_rank, unknown_rank));
            }
            best
        }
        CnfStep::ExistsRefuteSkolem {
            sk_sym,
            args,
            inner,
        }
        | CnfStep::ForallProveSkolem {
            sk_sym,
            args,
            inner,
        } => {
            let g_args: Vec<FoTerm> = args
                .iter()
                .map(|a| ground_term(a, ground_subst, table))
                .collect();
            let sk_t = FoTerm::app(*sk_sym, g_args);
            max_skolem_rank_in_term(&sk_t, table, sk_rank, unknown_rank).max(
                max_skolem_rank_in_cnf_step(inner, ground_subst, table, sk_rank, unknown_rank),
            )
        }
    }
}

/// Topologically sort Skolem terms so every proper Skolem subterm precedes its enclosing
/// Skolem, breaking ties among incomparable Skolems by **descending rewrite-graph degree**
/// (`(degree DESC, weight ASC, term ASC)`). Opening high-degree star centers BEFORE their
/// leaves keeps star/tree rewrite graphs chordal with ZERO `C(k, 2)` fill-in!
pub(super) fn sort_skolems_topo_by_degree(
    skolems: &mut Vec<FoTerm>,
    rewrite_pairs: &BTreeSet<(FoTerm, FoTerm)>,
) {
    let n = skolems.len();
    if n <= 1 {
        return;
    }
    skolems.sort_by(|a, b| (a.weight(), a).cmp(&(b.weight(), b)));
    if rewrite_pairs.is_empty() {
        return;
    }
    let idx_of: BTreeMap<&FoTerm, usize> =
        skolems.iter().enumerate().map(|(i, s)| (s, i)).collect();
    let mut deg = vec![0usize; n];
    for (a, b) in rewrite_pairs {
        if let (Some(&ia), Some(&ib)) = (idx_of.get(a), idx_of.get(b)) {
            if ia != ib {
                deg[ia] += 1;
                deg[ib] += 1;
            }
        }
    }
    if deg.iter().all(|&d| d <= 1) {
        return;
    }
    // Build strict proper-subterm dependency edges `sub -> parent`.
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut in_deg = vec![0usize; n];
    fn collect_sub_edges(
        t: &FoTerm,
        parent_idx: usize,
        is_root: bool,
        idx_of: &BTreeMap<&FoTerm, usize>,
        deps: &mut BTreeSet<usize>,
    ) {
        if !is_root {
            if let Some(&sub_idx) = idx_of.get(t) {
                if sub_idx != parent_idx {
                    deps.insert(sub_idx);
                }
            }
        }
        if let FoTerm::App(_, args) = t {
            for a in args {
                collect_sub_edges(a, parent_idx, false, idx_of, deps);
            }
        }
    }
    for (p_idx, sk) in skolems.iter().enumerate() {
        let mut deps = BTreeSet::new();
        collect_sub_edges(sk, p_idx, true, &idx_of, &mut deps);
        in_deg[p_idx] = deps.len();
        for sub_idx in deps {
            children[sub_idx].push(p_idx);
        }
    }
    // Deterministic Kahn topological order choosing max `deg`, then min `(weight, idx)`.
    let mut ready: Vec<usize> = (0..n).filter(|&i| in_deg[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while !ready.is_empty() {
        let best_pos = ready
            .iter()
            .enumerate()
            .min_by(|&(_, &a), &(_, &b)| {
                deg[b]
                    .cmp(&deg[a])
                    .then_with(|| skolems[a].weight().cmp(&skolems[b].weight()))
                    .then_with(|| a.cmp(&b))
            })
            .map(|(pos, _)| pos)
            .unwrap();
        let u = ready.swap_remove(best_pos);
        order.push(u);
        for &v in &children[u] {
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                ready.push(v);
            }
        }
    }
    if order.len() == n {
        let old = std::mem::take(skolems);
        *skolems = order.into_iter().map(|i| old[i].clone()).collect();
    }
}

/// Build the direct (unfilled) peer map from exact `rewrite_pairs` over `sorted_skolems`.
/// Tried first to avoid exponential fill-in on star-shaped Skolem rewrite graphs; falls
/// back to `build_chordal_peers` only if direct peers hit `CoreCheck` on a missing peer triangle.
pub(super) fn build_direct_peers(
    sorted_skolems: &[FoTerm],
    rewrite_pairs: &BTreeSet<(FoTerm, FoTerm)>,
) -> BTreeMap<FoTerm, Vec<FoTerm>> {
    let mut peers_by_skolem: BTreeMap<FoTerm, Vec<FoTerm>> = BTreeMap::new();
    if rewrite_pairs.is_empty() {
        return peers_by_skolem;
    }
    let n_sk = sorted_skolems.len();
    let sk_index: BTreeMap<&FoTerm, usize> = sorted_skolems
        .iter()
        .enumerate()
        .map(|(i, sk)| (sk, i))
        .collect();
    let mut earlier_peers: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n_sk];
    for (a, b) in rewrite_pairs {
        if let (Some(&ia), Some(&ib)) = (sk_index.get(a), sk_index.get(b)) {
            if ia < ib {
                earlier_peers[ib].insert(ia);
            } else if ib < ia {
                earlier_peers[ia].insert(ib);
            }
        }
    }
    for (v, ps) in earlier_peers.into_iter().enumerate() {
        if !ps.is_empty() {
            let earlier: Vec<FoTerm> = ps.into_iter().map(|u| sorted_skolems[u].clone()).collect();
            peers_by_skolem.insert(sorted_skolems[v].clone(), earlier);
        }
    }
    peers_by_skolem
}

/// Build the minimal reverse-chordal peer map from `rewrite_pairs` over `sorted_skolems`.
/// Whenever `v` has `>= 2` earlier peers `u < w < v`, adds fill-in edge `(u, w)` so
/// `reuse_peer_and_reconstruct` always finds `(peer, other)` in `sk_neq_hyp` without
/// turning sparse rewrite paths/trees into exponential cliques.
pub(super) fn build_chordal_peers(
    sorted_skolems: &[FoTerm],
    rewrite_pairs: &BTreeSet<(FoTerm, FoTerm)>,
) -> BTreeMap<FoTerm, Vec<FoTerm>> {
    let mut peers_by_skolem: BTreeMap<FoTerm, Vec<FoTerm>> = BTreeMap::new();
    if rewrite_pairs.is_empty() {
        return peers_by_skolem;
    }
    let n_sk = sorted_skolems.len();
    let sk_index: BTreeMap<&FoTerm, usize> = sorted_skolems
        .iter()
        .enumerate()
        .map(|(i, sk)| (sk, i))
        .collect();
    let mut earlier_peers: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n_sk];
    for (a, b) in rewrite_pairs {
        if let (Some(&ia), Some(&ib)) = (sk_index.get(a), sk_index.get(b)) {
            if ia < ib {
                earlier_peers[ib].insert(ia);
            } else if ib < ia {
                earlier_peers[ia].insert(ib);
            }
        }
    }
    for v in (0..n_sk).rev() {
        if earlier_peers[v].len() >= 2 {
            let ps: Vec<usize> = earlier_peers[v].iter().copied().collect();
            for i in 0..ps.len() {
                for j in (i + 1)..ps.len() {
                    earlier_peers[ps[j]].insert(ps[i]);
                }
            }
        }
    }
    for (v, ps) in earlier_peers.into_iter().enumerate() {
        if !ps.is_empty() {
            let earlier: Vec<FoTerm> = ps.into_iter().map(|u| sorted_skolems[u].clone()).collect();
            peers_by_skolem.insert(sorted_skolems[v].clone(), earlier);
        }
    }
    peers_by_skolem
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::term::SymId;

    #[test]
    fn chordal_peers_fills_common_child_triangles_without_clique_blowup_on_paths() {
        let sk = |c: u32| FoTerm::app(SymId(10), [FoTerm::constant(SymId(c))]);
        let s0 = sk(0);
        let s1 = sk(1);
        let s2 = sk(2);
        let s3 = sk(3);
        let sorted = vec![s0.clone(), s1.clone(), s2.clone(), s3.clone()];

        // 1. Common-child V-shape `(s0, s2)` + `(s1, s2)` adds fill-in `(s0, s1)`.
        let mut v_pairs = BTreeSet::new();
        v_pairs.insert((s0.clone(), s2.clone()));
        v_pairs.insert((s1.clone(), s2.clone()));
        let v_peers = build_chordal_peers(&sorted, &v_pairs);
        assert_eq!(v_peers.get(&s2), Some(&vec![s0.clone(), s1.clone()]));
        assert_eq!(v_peers.get(&s1), Some(&vec![s0.clone()]));
        assert!(!v_peers.contains_key(&s0));

        // 2. Sparse path `s0 - s1 - s2 - s3` adds ZERO extra clique fill-in edges.
        let mut p_pairs = BTreeSet::new();
        p_pairs.insert((s0.clone(), s1.clone()));
        p_pairs.insert((s1.clone(), s2.clone()));
        p_pairs.insert((s2.clone(), s3.clone()));
        let p_peers = build_chordal_peers(&sorted, &p_pairs);
        assert_eq!(p_peers.get(&s1), Some(&vec![s0.clone()]));
        assert_eq!(p_peers.get(&s2), Some(&vec![s1.clone()]));
        assert_eq!(p_peers.get(&s3), Some(&vec![s2.clone()]));
    }

    #[test]
    fn r44b_sort_skolems_topo_by_degree_opens_star_center_first_and_respects_subterms() {
        // Star graph where heavier center `c` (`weight = 4`) connects to 4 lighter leaves
        // `l0..l3` (`weight = 2`): center MUST open first so neither direct nor chordal
        // peers suffers `C(4, 2) = 6` clique fill-in!
        let f = SymId(1);
        let sk = SymId(10);
        let center = FoTerm::app(
            sk,
            [FoTerm::app(f, [FoTerm::app(f, [FoTerm::constant(SymId(20))])])],
        );
        let leaves: Vec<FoTerm> = (0..4u32)
            .map(|i| FoTerm::app(sk, [FoTerm::constant(SymId(30 + i))]))
            .collect();
        let mut pairs = BTreeSet::new();
        for l in &leaves {
            pairs.insert((l.clone(), center.clone()));
        }
        let mut sks = leaves.clone();
        sks.push(center.clone());
        sort_skolems_topo_by_degree(&mut sks, &pairs);
        assert_eq!(sks[0], center, "high-degree star center must open before its leaves");
        let direct = build_direct_peers(&sks, &pairs);
        let chordal = build_chordal_peers(&sks, &pairs);
        assert_eq!(direct, chordal, "star-center-first order eliminates all chordal fill-in");
        assert_eq!(direct.values().map(Vec::len).sum::<usize>(), 4);

        // Strict proper-subterm precedence overrides rewrite degree:
        // `outer = sk_o(inner)` has degree 3 while `inner` has degree 0 -> `inner` MUST precede `outer`!
        let inner = FoTerm::app(SymId(11), [FoTerm::constant(SymId(40))]);
        let outer = FoTerm::app(SymId(12), [inner.clone()]);
        let peer_a = FoTerm::app(SymId(12), [FoTerm::constant(SymId(41))]);
        let peer_b = FoTerm::app(SymId(12), [FoTerm::constant(SymId(42))]);
        let peer_c = FoTerm::app(SymId(12), [FoTerm::constant(SymId(43))]);
        let mut sub_pairs = BTreeSet::new();
        for p in [&peer_a, &peer_b, &peer_c] {
            sub_pairs.insert((outer.clone(), p.clone()));
        }
        let mut sub_sks = vec![outer.clone(), peer_a, peer_b, peer_c, inner.clone()];
        sort_skolems_topo_by_degree(&mut sub_sks, &sub_pairs);
        let pos_inner = sub_sks.iter().position(|x| x == &inner).unwrap();
        let pos_outer = sub_sks.iter().position(|x| x == &outer).unwrap();
        assert!(
            pos_inner < pos_outer,
            "proper Skolem subterm must always precede its enclosing Skolem"
        );
    }
}
