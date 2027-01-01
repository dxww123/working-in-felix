//! Visit ground clause instances in dependency order. Record Skolem applications
//! and the argument rewrites that may require a congruence split.

mod beta;

use super::dag::{GroundClauseKey, GroundDagNode};
use super::ground::{atom_arg, ground_lit, ground_term, lift_ground_subst};
use crate::engines::superposition::calculus::{ClauseArena, SatAtom, SatLit, SplitPart, StepOrigin};
use crate::engines::superposition::cnf::CnfStep;
use crate::engines::superposition::term::{ClauseId, FoAtom, FoLit, FoSubst, FoTerm, SymTable, VarId};
use crate::reconstruct::ReconstructError;
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct SkolemScan {
    pub(super) skolems: BTreeSet<FoTerm>,
    /// Pairs `(a, b)` of distinct ground Skolem terms sharing the same `SymId` where
    /// a rewrite or a `HoBetaSubst` step rewrote `a` into `b` (or vice versa).
    pub(super) rewrite_pairs: BTreeSet<(FoTerm, FoTerm)>,
    /// Per-`AvatarExport` branch Skolems and rewrite pairs; Skolems strictly local to a
    /// single `AvatarExport` (and disconnected from root Skolems) stay branch-local so they
    /// open inside `avatar_export` where AVATAR-assumed equalities are already in scope.
    pub(super) avatar_export_skolems: Vec<(BTreeSet<FoTerm>, BTreeSet<(FoTerm, FoTerm)>)>,
    /// Referenced `StepOrigin::UniversalLift` clauses to be hoisted ONCE at the root.
    pub(super) used_lifts: BTreeSet<ClauseId>,
}

fn collect_skolems_in_term<G: Clone + Ord>(
    term: &FoTerm,
    table: &SymTable<G>,
    out: &mut BTreeSet<FoTerm>,
) {
    if let FoTerm::App(sym, args) = term {
        if table.is_skolem(*sym) {
            out.insert(term.clone());
        }
        for a in args {
            collect_skolems_in_term(a, table, out);
        }
    }
}

fn collect_skolems_in_lit<G: Clone + Ord>(
    lit: &FoLit,
    table: &SymTable<G>,
    out: &mut BTreeSet<FoTerm>,
) {
    match &lit.atom {
        FoAtom::Pred(_, args) => {
            for a in args {
                collect_skolems_in_term(a, table, out);
            }
        }
        FoAtom::Eq(l, r) => {
            collect_skolems_in_term(l, table, out);
            collect_skolems_in_term(r, table, out);
        }
    }
}

fn collect_skolems_in_sat_lit<G: Clone + Ord>(
    sl: &SatLit,
    arena: &ClauseArena,
    table: &SymTable<G>,
    out: &mut BTreeSet<FoTerm>,
) {
    match &sl.atom {
        SatAtom::Ground(a) => collect_skolems_in_lit(
            &FoLit {
                positive: sl.positive,
                atom: a.clone(),
            },
            table,
            out,
        ),
        SatAtom::Comp(comp_id) => {
            for l in &arena.avatar_comps[*comp_id as usize].lits {
                collect_skolems_in_lit(l, table, out);
            }
        }
    }
}

fn collect_skolems_in_cnf_step<G: Clone + Ord>(
    step: &CnfStep,
    ground_subst: &FoSubst,
    table: &SymTable<G>,
    out: &mut BTreeSet<FoTerm>,
) {
    match step {
        CnfStep::Leaf | CnfStep::GeneralSplitComp { .. } => {}
        CnfStep::GeneralSplitRem { parent_step, .. } => {
            collect_skolems_in_cnf_step(parent_step, ground_subst, table, out);
        }
        CnfStep::Not(s)
        | CnfStep::BetaEtaConvert { inner: s, .. }
        | CnfStep::AndRefuteLeft(s)
        | CnfStep::AndRefuteRight(s)
        | CnfStep::OrProveLeft(s)
        | CnfStep::OrProveRight(s)
        | CnfStep::ImpProveByRefuteAnt(s)
        | CnfStep::ImpProveByProveConcl(s) => {
            collect_skolems_in_cnf_step(s, ground_subst, table, out);
        }
        CnfStep::AndProve(a, b)
        | CnfStep::OrRefute(a, b)
        | CnfStep::ImpRefute(a, b)
        | CnfStep::IffRefuteFwd(a, b)
        | CnfStep::IffRefuteBwd(a, b)
        | CnfStep::IffProve { fwd: a, bwd: b } => {
            collect_skolems_in_cnf_step(a, ground_subst, table, out);
            collect_skolems_in_cnf_step(b, ground_subst, table, out);
        }
        CnfStep::ForallRefute { var, inner } | CnfStep::ExistsProve { var, inner } => {
            let g = ground_term(&FoTerm::Var(*var), ground_subst, table);
            collect_skolems_in_term(&g, table, out);
            collect_skolems_in_cnf_step(inner, ground_subst, table, out);
        }
        CnfStep::ForallRefuteTerm { term, inner } => {
            let g = ground_term(term, ground_subst, table);
            collect_skolems_in_term(&g, table, out);
            collect_skolems_in_cnf_step(inner, ground_subst, table, out);
        }
        CnfStep::LambdaDefUnpack { vars, inner, .. } => {
            for &v in vars {
                let g = ground_term(&FoTerm::Var(v), ground_subst, table);
                collect_skolems_in_term(&g, table, out);
            }
            collect_skolems_in_cnf_step(inner, ground_subst, table, out);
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
            let sk_term = FoTerm::app(*sk_sym, g_args);
            collect_skolems_in_term(&sk_term, table, out);
            collect_skolems_in_cnf_step(inner, ground_subst, table, out);
        }
    }
}

fn record_skolem_rewrites_along_path<G: Clone + Ord>(
    before: &FoTerm,
    after: &FoTerm,
    path: &[usize],
    table: &SymTable<G>,
    scan: &mut SkolemScan,
) {
    if path.is_empty() {
        return;
    }
    if let (FoTerm::App(f1, a1), FoTerm::App(f2, a2)) = (before, after) {
        if f1 == f2 && a1.len() == a2.len() {
            if table.is_skolem(*f1) && before != after {
                let (lo, hi) = if (before.weight(), before) <= (after.weight(), after) {
                    (before.clone(), after.clone())
                } else {
                    (after.clone(), before.clone())
                };
                scan.rewrite_pairs.insert((lo, hi));
            }
            let idx = path[0];
            if idx < a1.len() {
                record_skolem_rewrites_along_path(&a1[idx], &a2[idx], &path[1..], table, scan);
            }
        }
    }
}

const MAX_TOPO_NODES: usize = 24_576;

pub(super) fn collect_refutation_topo_and_skolems<G: Clone + Ord>(
    cid: ClauseId,
    ground_subst: &FoSubst,
    arena: &ClauseArena,
    table: &SymTable<G>,
    visited: &mut BTreeSet<GroundClauseKey>,
    topo: &mut Vec<GroundDagNode>,
    scan: &mut SkolemScan,
) -> Result<GroundClauseKey, ReconstructError> {
    let clause = arena.get(cid);
    let g_lits: Vec<FoLit> = clause
        .lits
        .iter()
        .map(|l| ground_lit(l, ground_subst, table))
        .collect();
    let key = (cid, g_lits.clone());
    if !visited.insert(key.clone()) {
        return Ok(key);
    }
    if visited.len() > MAX_TOPO_NODES {
        return Err(ReconstructError::ProofNodeLimitExceeded);
    }
    for l in &g_lits {
        collect_skolems_in_lit(l, table, &mut scan.skolems);
    }

    let mut parents = Vec::new();
    match &clause.origin {
        StepOrigin::Input(meta) => {
            collect_skolems_in_cnf_step(&meta.step, ground_subst, table, &mut scan.skolems);
        }
        StepOrigin::GroundEufLemma
        | StepOrigin::DynamicAlias
        | StepOrigin::LiftGuardAssume { .. }
        | StepOrigin::AvatarAssume
        | StepOrigin::AvatarAssumeComp { .. } => {}
        StepOrigin::UniversalLift { .. } => return Err(ReconstructError::CoreCheck),
        StepOrigin::AvatarExport { inner, assumed } => {
            for a in assumed {
                collect_skolems_in_sat_lit(a, arena, table, &mut scan.skolems);
            }
            if let Some(slits) = arena.sat_clauses.get(&cid) {
                for sl in slits {
                    collect_skolems_in_sat_lit(sl, arena, table, &mut scan.skolems);
                }
            }
            // Collect ground Skolem terms inside this `AvatarExport` branch into `sub_scan`.
            // Skolems shared across `>= 2` branches or connected to root Skolems are promoted
            // in `GroundPlan::collect`; Skolems strictly local to this single branch stay
            // branch-local so `avatar_export` opens them with `assumed` equalities in scope.
            let mut sub_visited = BTreeSet::new();
            let mut sub_topo = Vec::new();
            let mut sub_scan = SkolemScan::default();
            let empty = FoSubst::new();
            collect_refutation_topo_and_skolems(
                *inner,
                &empty,
                arena,
                table,
                &mut sub_visited,
                &mut sub_topo,
                &mut sub_scan,
            )?;
            for (nested_sk, nested_pairs) in std::mem::take(&mut sub_scan.avatar_export_skolems) {
                sub_scan.skolems.extend(nested_sk);
                sub_scan.rewrite_pairs.extend(nested_pairs);
            }
            scan.used_lifts.extend(sub_scan.used_lifts);
            let sub_has_rewrites = !sub_scan.rewrite_pairs.is_empty();
            if !sub_scan.skolems.is_empty() || sub_has_rewrites {
                scan.avatar_export_skolems
                    .push((sub_scan.skolems, sub_scan.rewrite_pairs));
            }
            // If this `AvatarExport` performed any Skolem-argument rewrites, expose its
            // assumption-free (`!dep_assume`) positive unit equalities (and their
            // assumption-free ancestor cones) as non-root helper nodes in `topo` so root
            // `ReadyEqualities::match_peer` / `refute_disequality` can prove peer argument
            // equalities directly without exponential Skolem congruence splitting!
            if sub_has_rewrites && !sub_topo.is_empty() {
                let mut sub_idx = std::collections::BTreeMap::new();
                let mut dep_assume = vec![false; sub_topo.len()];
                let mut want = vec![false; sub_topo.len()];
                for (si, sn) in sub_topo.iter().enumerate() {
                    sub_idx.insert(&sn.key, si);
                    let self_dep = arena.sat_clauses.contains_key(&sn.cid)
                        || matches!(
                            arena.get(sn.cid).origin,
                            StepOrigin::AvatarAssume
                                | StepOrigin::AvatarAssumeComp { .. }
                                | StepOrigin::AvatarExport { .. }
                                | StepOrigin::AvatarSplit { .. }
                                | StepOrigin::LiftGuardAssume { .. }
                                | StepOrigin::SatChain { .. }
                        );
                    let par_dep = sn
                        .parents
                        .iter()
                        .any(|pk| sub_idx.get(pk).is_some_and(|&pi| dep_assume[pi]));
                    dep_assume[si] = self_dep || par_dep;
                    if !dep_assume[si]
                        && sn.g_lits.len() == 1
                        && sn.g_lits[0].positive
                        && matches!(sn.g_lits[0].atom, FoAtom::Eq(_, _))
                    {
                        want[si] = true;
                    }
                }
                for si in (0..sub_topo.len()).rev() {
                    if want[si] {
                        for pk in &sub_topo[si].parents {
                            if let Some(&pi) = sub_idx.get(pk) {
                                if !dep_assume[pi] {
                                    want[pi] = true;
                                }
                            }
                        }
                    }
                }
                let wanted_cnt = want.iter().filter(|&&w| w).count();
                if wanted_cnt > 0
                    && wanted_cnt <= 512
                    && visited.len().saturating_add(wanted_cnt) <= MAX_TOPO_NODES
                {
                    for (si, sn) in sub_topo.into_iter().enumerate() {
                        if want[si] && visited.insert(sn.key.clone()) {
                            topo.push(sn);
                        }
                    }
                }
            }
        }
        StepOrigin::AvatarSplit {
            parent,
            assumed,
            parts,
        } => {
            for a in assumed {
                collect_skolems_in_sat_lit(a, arena, table, &mut scan.skolems);
            }
            let p_lits = &arena.get(*parent).lits;
            let mut dummy_ground = FoSubst::new();
            let mut dummy_lvl = 0u32;
            for part in parts {
                match part {
                    SplitPart::Ground { parent_lit_idx } => {
                        if let Some(l) = p_lits.get(*parent_lit_idx) {
                            collect_skolems_in_lit(l, table, &mut scan.skolems);
                        }
                    }
                    SplitPart::Comp {
                        comp_id, var_map, ..
                    } => {
                        let comp = &arena.avatar_comps[*comp_id as usize];
                        for l in &comp.lits {
                            collect_skolems_in_lit(l, table, &mut scan.skolems);
                        }
                        for (j, &orig_var) in var_map.iter().enumerate() {
                            let sort = comp.var_sorts[j];
                            dummy_ground.bind(orig_var, FoTerm::Var(VarId::rigid_binder(dummy_lvl, sort)));
                            dummy_lvl += 1;
                        }
                    }
                }
            }
            // Scan `parent`'s ancestor cone for purely ground Skolems & ground rewrite pairs
            // (rigid-binder-dependent Skolems stay local to `open_skolems_for_leaf`).
            let mut sub_visited = BTreeSet::new();
            let mut sub_topo = Vec::new();
            let mut sub_scan = SkolemScan::default();
            collect_refutation_topo_and_skolems(
                *parent,
                &dummy_ground,
                arena,
                table,
                &mut sub_visited,
                &mut sub_topo,
                &mut sub_scan,
            )?;
            for sk in sub_scan.skolems {
                if sk.is_ground() {
                    scan.skolems.insert(sk);
                }
            }
            for (a, b) in sub_scan.rewrite_pairs {
                if a.is_ground() && b.is_ground() {
                    scan.rewrite_pairs.insert((a, b));
                }
            }
            scan.used_lifts.extend(sub_scan.used_lifts);
        }
        StepOrigin::UnitPredDiseq {
            pos_c,
            neg_c,
            neg_offset,
            mgu,
            ..
        } => {
            let p_cl = arena.get(*pos_c);
            let n_cl = arena.get(*neg_c);
            let p_step = match &p_cl.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let n_step = match &n_cl.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let g_p = lift_ground_subst(&p_cl.lits, p_step, 0, mgu, ground_subst, table);
            let g_n = lift_ground_subst(&n_cl.lits, n_step, *neg_offset, mgu, ground_subst, table);
            parents.push(collect_refutation_topo_and_skolems(
                *pos_c, &g_p, arena, table, visited, topo, scan,
            )?);
            parents.push(collect_refutation_topo_and_skolems(
                *neg_c, &g_n, arena, table, visited, topo, scan,
            )?);
        }
        StepOrigin::SatChain { steps, conflict } => {
            if let Some(slits) = arena.sat_clauses.get(&cid) {
                for sl in slits {
                    collect_skolems_in_sat_lit(sl, arena, table, &mut scan.skolems);
                }
            }
            for &(_, scid) in steps {
                parents.push(collect_refutation_topo_and_skolems(
                    scid,
                    ground_subst,
                    arena,
                    table,
                    visited,
                    topo,
                    scan,
                )?);
            }
            parents.push(collect_refutation_topo_and_skolems(
                *conflict,
                ground_subst,
                arena,
                table,
                visited,
                topo,
                scan,
            )?);
        }
        StepOrigin::DedupLit { parent, .. }
        | StepOrigin::ArgCong { parent, .. }
        | StepOrigin::BoolEqSimp { parent, .. }
        | StepOrigin::BoolEqExpand { parent, .. }
        | StepOrigin::BoolUnitToEq { parent, .. }
        | StepOrigin::BoolPropExpand { parent, .. }
        | StepOrigin::NegExt { parent, .. } => {
            let p_clause = arena.get(*parent);
            let p_step = match &p_clause.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let p_ground = lift_ground_subst(
                &p_clause.lits,
                p_step,
                0,
                &FoSubst::new(),
                ground_subst,
                table,
            );
            parents.push(collect_refutation_topo_and_skolems(
                *parent, &p_ground, arena, table, visited, topo, scan,
            )?);
        }
        StepOrigin::PosExt {
            parent,
            lit_idx,
            ext_var,
            diff_sym,
        } => {
            if let Some(FoLit {
                positive: true,
                atom: FoAtom::Eq(g_f, g_g),
            }) = g_lits.get(*lit_idx)
            {
                if g_f != g_g {
                    let diff_term = FoTerm::app(*diff_sym, vec![g_f.clone(), g_g.clone()]);
                    collect_skolems_in_term(&diff_term, table, &mut scan.skolems);
                    let mut ext_subst = FoSubst::new();
                    ext_subst.bind(*ext_var, diff_term);
                    let p_clause = arena.get(*parent);
                    let p_step = match &p_clause.origin {
                        StepOrigin::Input(m) => Some(m.step.as_ref()),
                        _ => None,
                    };
                    let p_ground =
                        lift_ground_subst(&p_clause.lits, p_step, 0, &ext_subst, ground_subst, table);
                    parents.push(collect_refutation_topo_and_skolems(
                        *parent, &p_ground, arena, table, visited, topo, scan,
                    )?);
                }
            }
        }
        StepOrigin::PosPredExt {
            fwd,
            bwd,
            fwd_var,
            bwd_var,
            diff_sym,
        } => {
            if let [FoLit {
                positive: true,
                atom: FoAtom::Eq(g_f, g_g),
            }] = g_lits.as_slice()
            {
                if g_f != g_g {
                    let diff_term = FoTerm::app(*diff_sym, vec![g_f.clone(), g_g.clone()]);
                    collect_skolems_in_term(&diff_term, table, &mut scan.skolems);
                    for &(p_cid, ext_var) in &[(*fwd, *fwd_var), (*bwd, *bwd_var)] {
                        let mut ext_subst = FoSubst::new();
                        ext_subst.bind(ext_var, diff_term.clone());
                        let p_clause = arena.get(p_cid);
                        let p_step = match &p_clause.origin {
                            StepOrigin::Input(m) => Some(m.step.as_ref()),
                            _ => None,
                        };
                        let p_ground = lift_ground_subst(
                            &p_clause.lits,
                            p_step,
                            0,
                            &ext_subst,
                            ground_subst,
                            table,
                        );
                        parents.push(collect_refutation_topo_and_skolems(
                            p_cid, &p_ground, arena, table, visited, topo, scan,
                        )?);
                    }
                }
            }
        }
        StepOrigin::DirectGuardStrip {
            parent,
            subst,
            guard_units,
        } => {
            let p_clause = arena.get(*parent);
            let StepOrigin::UniversalLift {
                vars, inner_root, ..
            } = &p_clause.origin
            else {
                return Err(ReconstructError::CoreCheck);
            };
            for &v in vars {
                let raw_t = subst.apply_term(&FoTerm::Var(v));
                let t_g = ground_term(&raw_t, ground_subst, table);
                collect_skolems_in_term(&t_g, table, &mut scan.skolems);
            }
            if scan.used_lifts.insert(*parent) {
                let mut dummy_ground = FoSubst::new();
                for (j, &v) in vars.iter().enumerate() {
                    dummy_ground
                        .bind(v, FoTerm::Var(VarId::rigid_binder(j as u32, v.sort())));
                }
                let mut sub_visited = BTreeSet::new();
                let mut sub_topo = Vec::new();
                let mut sub_scan = SkolemScan::default();
                collect_refutation_topo_and_skolems(
                    *inner_root,
                    &dummy_ground,
                    arena,
                    table,
                    &mut sub_visited,
                    &mut sub_topo,
                    &mut sub_scan,
                )?;
                scan.used_lifts.extend(sub_scan.used_lifts);
                for sk in sub_scan.skolems {
                    if sk.is_ground() {
                        scan.skolems.insert(sk);
                    }
                }
            }
            for &u_cid in guard_units {
                parents.push(collect_refutation_topo_and_skolems(
                    u_cid,
                    ground_subst,
                    arena,
                    table,
                    visited,
                    topo,
                    scan,
                )?);
            }
        }
        StepOrigin::GroundInstance { parent, subst } => {
            let p_clause = arena.get(*parent);
            if let StepOrigin::UniversalLift {
                vars, inner_root, ..
            } = &p_clause.origin
            {
                if scan.used_lifts.insert(*parent) {
                    let mut dummy_ground = FoSubst::new();
                    for (j, &v) in vars.iter().enumerate() {
                        dummy_ground
                            .bind(v, FoTerm::Var(VarId::rigid_binder(j as u32, v.sort())));
                    }
                    let mut sub_visited = BTreeSet::new();
                    let mut sub_topo = Vec::new();
                    let mut sub_scan = SkolemScan::default();
                    collect_refutation_topo_and_skolems(
                        *inner_root,
                        &dummy_ground,
                        arena,
                        table,
                        &mut sub_visited,
                        &mut sub_topo,
                        &mut sub_scan,
                    )?;
                    // Propagate any nested `UniversalLift` dependencies to the root scan.
                    scan.used_lifts.extend(sub_scan.used_lifts);
                    for sk in sub_scan.skolems {
                        if sk.is_ground() {
                            scan.skolems.insert(sk);
                        }
                    }
                }
            } else {
                let p_step = match &p_clause.origin {
                    StepOrigin::Input(m) => Some(m.step.as_ref()),
                    _ => None,
                };
                let p_ground =
                    lift_ground_subst(&p_clause.lits, p_step, 0, subst, ground_subst, table);
                parents.push(collect_refutation_topo_and_skolems(
                    *parent, &p_ground, arena, table, visited, topo, scan,
                )?);
            }
        }
        StepOrigin::HoBetaSubst(data) => {
            let p_clause = arena.get(data.parent);
            let p_step = match &p_clause.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let p_ground =
                lift_ground_subst(&p_clause.lits, p_step, 0, &data.subst, ground_subst, table);
            let p_key = collect_refutation_topo_and_skolems(
                data.parent,
                &p_ground,
                arena,
                table,
                visited,
                topo,
                scan,
            )?;
            beta::record_rewrites(&p_key.1, &data.actions, &g_lits, table, scan);
            parents.push(p_key);
        }
        StepOrigin::LeibnizElim(data) => {
            let p_clause = arena.get(data.parent);
            let p_step = match &p_clause.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let p_ground =
                lift_ground_subst(&p_clause.lits, p_step, 0, &data.subst, ground_subst, table);
            parents.push(collect_refutation_topo_and_skolems(
                data.parent,
                &p_ground,
                arena,
                table,
                visited,
                topo,
                scan,
            )?);
        }
        StepOrigin::FoolParamod {
            parent,
            lit_idx,
            arg_index,
            path,
            ..
        }
        | StepOrigin::BoolHoist {
            parent,
            lit_idx,
            arg_index,
            path,
            ..
        }
        | StepOrigin::EtaReduce {
            parent,
            lit_idx,
            arg_index,
            path,
            ..
        } => {
            let p_clause = arena.get(*parent);
            let p_step = match &p_clause.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let p_ground = lift_ground_subst(
                &p_clause.lits,
                p_step,
                0,
                &FoSubst::new(),
                ground_subst,
                table,
            );
            let before_lit = ground_lit(&p_clause.lits[*lit_idx], &p_ground, table);
            let after_lit = &g_lits[*lit_idx];
            if let (Some(bt), Some(at)) = (
                atom_arg(&before_lit.atom, *arg_index),
                atom_arg(&after_lit.atom, *arg_index),
            ) {
                record_skolem_rewrites_along_path(bt, at, path, table, scan);
            }
            parents.push(collect_refutation_topo_and_skolems(
                *parent, &p_ground, arena, table, visited, topo, scan,
            )?);
        }
        StepOrigin::BoolNarrow {
            parent,
            lit_idx,
            arg_index,
            path,
            subst,
        } => {
            let p_clause = arena.get(*parent);
            let p_step = match &p_clause.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let p_ground = lift_ground_subst(&p_clause.lits, p_step, 0, subst, ground_subst, table);
            let before_lit = ground_lit(&p_clause.lits[*lit_idx], &p_ground, table);
            let after_lit = &g_lits[*lit_idx];
            if let (Some(bt), Some(at)) = (
                atom_arg(&before_lit.atom, *arg_index),
                atom_arg(&after_lit.atom, *arg_index),
            ) {
                record_skolem_rewrites_along_path(bt, at, path, table, scan);
            }
            parents.push(collect_refutation_topo_and_skolems(
                *parent, &p_ground, arena, table, visited, topo, scan,
            )?);
        }
        StepOrigin::Factoring { parent, mgu, .. }
        | StepOrigin::EqualityResolution { parent, mgu, .. }
        | StepOrigin::EqualityFactoring { parent, mgu, .. } => {
            let p_clause = arena.get(*parent);
            let p_step = match &p_clause.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let p_ground = lift_ground_subst(&p_clause.lits, p_step, 0, mgu, ground_subst, table);
            parents.push(collect_refutation_topo_and_skolems(
                *parent, &p_ground, arena, table, visited, topo, scan,
            )?);
        }
        StepOrigin::Resolution {
            c1,
            c2,
            c2_offset,
            mgu,
            ..
        } => {
            let cl1 = arena.get(*c1);
            let cl2 = arena.get(*c2);
            let s1 = match &cl1.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let s2 = match &cl2.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let g1 = lift_ground_subst(&cl1.lits, s1, 0, mgu, ground_subst, table);
            let g2 = lift_ground_subst(&cl2.lits, s2, *c2_offset, mgu, ground_subst, table);
            parents.push(collect_refutation_topo_and_skolems(
                *c1, &g1, arena, table, visited, topo, scan,
            )?);
            parents.push(collect_refutation_topo_and_skolems(
                *c2, &g2, arena, table, visited, topo, scan,
            )?);
        }
        StepOrigin::Superposition {
            eq_c,
            target_c,
            target_lit,
            target_offset,
            arg_index,
            path,
            mgu,
            ..
        } => {
            let cl_eq = arena.get(*eq_c);
            let cl_tgt = arena.get(*target_c);
            let s_eq = match &cl_eq.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let s_tgt = match &cl_tgt.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let g_eq = lift_ground_subst(&cl_eq.lits, s_eq, 0, mgu, ground_subst, table);
            let g_tgt = lift_ground_subst(
                &cl_tgt.lits,
                s_tgt,
                *target_offset,
                mgu,
                ground_subst,
                table,
            );
            let before_lit = ground_lit(&cl_tgt.lits[*target_lit], &g_tgt, table);
            let after_lit = &g_lits[0];
            if let (Some(bt), Some(at)) = (
                atom_arg(&before_lit.atom, *arg_index),
                atom_arg(&after_lit.atom, *arg_index),
            ) {
                record_skolem_rewrites_along_path(bt, at, path, table, scan);
            }
            parents.push(collect_refutation_topo_and_skolems(
                *eq_c, &g_eq, arena, table, visited, topo, scan,
            )?);
            parents.push(collect_refutation_topo_and_skolems(
                *target_c, &g_tgt, arena, table, visited, topo, scan,
            )?);
        }
        StepOrigin::Demodulation {
            eq_c,
            target_c,
            target_lit,
            arg_index,
            path,
            matcher,
            ..
        }
        | StepOrigin::LambdaSup {
            eq_c,
            target_c,
            target_lit,
            arg_index,
            path,
            matcher,
            ..
        } => {
            let cl_eq = arena.get(*eq_c);
            let cl_tgt = arena.get(*target_c);
            let s_eq = match &cl_eq.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let s_tgt = match &cl_tgt.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let g_tgt =
                lift_ground_subst(&cl_tgt.lits, s_tgt, 0, &FoSubst::new(), ground_subst, table);
            let g_eq = lift_ground_subst(&cl_eq.lits, s_eq, 0, matcher, &g_tgt, table);
            let before_lit = ground_lit(&cl_tgt.lits[*target_lit], &g_tgt, table);
            let after_lit = &g_lits[*target_lit];
            if let (Some(bt), Some(at)) = (
                atom_arg(&before_lit.atom, *arg_index),
                atom_arg(&after_lit.atom, *arg_index),
            ) {
                record_skolem_rewrites_along_path(bt, at, path, table, scan);
            }
            parents.push(collect_refutation_topo_and_skolems(
                *eq_c, &g_eq, arena, table, visited, topo, scan,
            )?);
            parents.push(collect_refutation_topo_and_skolems(
                *target_c, &g_tgt, arena, table, visited, topo, scan,
            )?);
        }
        StepOrigin::UnitCut { parent, cuts } => {
            let p_cl = arena.get(*parent);
            let p_step = match &p_cl.origin {
                StepOrigin::Input(m) => Some(m.step.as_ref()),
                _ => None,
            };
            let g_parent =
                lift_ground_subst(&p_cl.lits, p_step, 0, &FoSubst::new(), ground_subst, table);
            parents.push(collect_refutation_topo_and_skolems(
                *parent, &g_parent, arena, table, visited, topo, scan,
            )?);
            for &(_, u_c, u_offset, _, ref matcher) in cuts {
                let u_cl = arena.get(u_c);
                let u_step = match &u_cl.origin {
                    StepOrigin::Input(m) => Some(m.step.as_ref()),
                    _ => None,
                };
                let g_u =
                    lift_ground_subst(&u_cl.lits, u_step, u_offset, matcher, &g_parent, table);
                parents.push(collect_refutation_topo_and_skolems(
                    u_c, &g_u, arena, table, visited, topo, scan,
                )?);
            }
        }
    }

    topo.push(GroundDagNode {
        cid,
        ground_subst: ground_subst.clone(),
        g_lits,
        key: key.clone(),
        parents,
    });
    Ok(key)
}
