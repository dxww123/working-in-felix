//! Choice-free Vampire-style `GeneralSplitting` over wide input clauses
//! (adapted from `vampire/Shell/GeneralSplitting.cpp`, 0-TCB via `TseitinDef`).
//!
//! For a wide non-ground clause `C = (∨ mdvLits(X_s, V_mdv)) ∨ (∨ otherLits(X_s, V_other))`
//! whose variable co-occurrence graph is non-complete (`minDeg < varCnt - 1`, `|X_s| <= 3`)
//! and where `mdvLits` is Skolem-free and `V_mdv` does not occur inside any Skolem term of `C`:
//! introduces a fresh definitional predicate `P_split(X_s) := ∀V_mdv. enc(mdvLits(X_s, V_mdv))`
//! and replaces `C` with:
//! - Component: `¬P_split(X_s) ∨ mdvLits` (pure `ForallElim` tautology, 0 premises)
//! - Remainder: `+P_split(X_s) ∨ otherLits` (proved directly from `C` via `ForallIntro`)
//!
//! Preserves exact equisatisfiability (zero choice axioms, zero Skolems, 100% 0-TCB).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::{CnfStep, InputClauseMeta, InputSource, RawInputClause};
use crate::engines::superposition::term::{FoAtom, FoLit, FoTerm, ProtoTerm, SymTable, VarId};
use crate::engines::BudgetTracker;

const MAX_SPLITS_PER_CLAUSE: usize = 3;
const MAX_TOTAL_SPLITS: usize = 96;
const MAX_SHARED_VARS: usize = 3;
const MIN_CLAUSE_LITS: usize = 4;

fn collect_skolem_vars_in_term<G: Clone + Ord>(
    term: &FoTerm,
    table: &SymTable<G>,
    inside_skolem: bool,
    out: &mut BTreeSet<VarId>,
) {
    match term {
        FoTerm::Var(v) => {
            if inside_skolem {
                out.insert(*v);
            }
        }
        FoTerm::App(sym, args) => {
            let now_sk = inside_skolem || table.is_skolem(*sym);
            for a in args {
                collect_skolem_vars_in_term(a, table, now_sk, out);
            }
        }
    }
}

fn term_has_skolem_or_alias<G: Clone + Ord>(term: &FoTerm, table: &SymTable<G>) -> bool {
    match term {
        FoTerm::Var(_) => false,
        FoTerm::App(sym, args) => {
            table.is_skolem(*sym)
                || matches!(
                    table.kind(*sym),
                    crate::engines::superposition::term::SymKind::Alias(_)
                )
                || args.iter().any(|a| term_has_skolem_or_alias(a, table))
        }
    }
}

fn lit_has_skolem_or_alias<G: Clone + Ord>(lit: &FoLit, table: &SymTable<G>) -> bool {
    match &lit.atom {
        FoAtom::Pred(sym, args) => {
            table.is_skolem(*sym)
                || args.iter().any(|a| term_has_skolem_or_alias(a, table))
        }
        FoAtom::Eq(l, r) => {
            term_has_skolem_or_alias(l, table) || term_has_skolem_or_alias(r, table)
        }
    }
}

fn collect_skolem_vars_in_step<G: Clone + Ord>(
    step: &CnfStep,
    table: &SymTable<G>,
    out: &mut BTreeSet<VarId>,
) {
    match step {
        CnfStep::Leaf | CnfStep::GeneralSplitComp { .. } => {}
        CnfStep::Not(s)
        | CnfStep::AndRefuteLeft(s)
        | CnfStep::AndRefuteRight(s)
        | CnfStep::OrProveLeft(s)
        | CnfStep::OrProveRight(s)
        | CnfStep::ImpProveByRefuteAnt(s)
        | CnfStep::ImpProveByProveConcl(s)
        | CnfStep::ForallRefute { inner: s, .. }
        | CnfStep::ExistsProve { inner: s, .. }
        | CnfStep::BetaEtaConvert { inner: s, .. }
        | CnfStep::LambdaDefUnpack { inner: s, .. } => collect_skolem_vars_in_step(s, table, out),
        CnfStep::ForallRefuteTerm { term, inner: s } => {
            collect_skolem_vars_in_term(term, table, false, out);
            collect_skolem_vars_in_step(s, table, out);
        }
        CnfStep::AndProve(a, b)
        | CnfStep::OrRefute(a, b)
        | CnfStep::ImpRefute(a, b)
        | CnfStep::IffRefuteFwd(a, b)
        | CnfStep::IffRefuteBwd(a, b)
        | CnfStep::IffProve { fwd: a, bwd: b } => {
            collect_skolem_vars_in_step(a, table, out);
            collect_skolem_vars_in_step(b, table, out);
        }
        CnfStep::ExistsRefuteSkolem { args, inner, .. }
        | CnfStep::ForallProveSkolem { args, inner, .. } => {
            for a in args {
                a.collect_vars(out);
            }
            collect_skolem_vars_in_step(inner, table, out);
        }
        CnfStep::GeneralSplitRem { parent_step, .. } => {
            collect_skolem_vars_in_step(parent_step, table, out);
        }
    }
}

fn split_rem_depth(mut step: &CnfStep) -> usize {
    let mut depth = 0usize;
    while let CnfStep::GeneralSplitRem { parent_step, .. } = step {
        depth += 1;
        step = parent_step;
    }
    depth
}

/// Attempt one Vampire `GeneralSplitting` step on `cl`. If successful, returns
/// `Some((comp_clause, rem_clause))` replacing `cl`.
fn try_split_once<G: Clone + Ord>(
    cl: &RawInputClause,
    table: &mut SymTable<G>,
) -> Option<(RawInputClause, RawInputClause)> {
    let clen = cl.lits.len();
    if clen < MIN_CLAUSE_LITS {
        return None;
    }
    // Only split direct `Hyp` / `Premise` clauses (and `TseitinPos`/`TseitinNeg` while pinning
    // every prior `+P_split` prefix and any Tseitin defining literal in `other_lits` so each
    // peeled `GeneralSplitRem` and inner `TseitinPos`/`TseitinNeg` sees its literal at index 0!).
    let is_tseitin = match cl.meta.source {
        InputSource::Hyp(_) | InputSource::Premise(_) => false,
        InputSource::TseitinPos(_) | InputSource::TseitinNeg(_) => true,
        _ => return None,
    };
    let pinned_prefix = (split_rem_depth(&cl.meta.step) + usize::from(is_tseitin)).min(clen);

    let mut lit_vars: Vec<BTreeSet<VarId>> = Vec::with_capacity(clen);
    let mut all_vars: BTreeSet<VarId> = BTreeSet::new();
    let mut adj: BTreeMap<VarId, BTreeSet<VarId>> = BTreeMap::new();
    let mut skolem_vars: BTreeSet<VarId> = BTreeSet::new();
    collect_skolem_vars_in_step(&cl.meta.step, table, &mut skolem_vars);

    for lit in &cl.lits {
        let mut lv = BTreeSet::new();
        lit.collect_vars(&mut lv);
        match &lit.atom {
            FoAtom::Pred(_, args) => {
                for a in args {
                    collect_skolem_vars_in_term(a, table, false, &mut skolem_vars);
                }
            }
            FoAtom::Eq(l, r) => {
                collect_skolem_vars_in_term(l, table, false, &mut skolem_vars);
                collect_skolem_vars_in_term(r, table, false, &mut skolem_vars);
            }
        }
        for &v1 in &lv {
            all_vars.insert(v1);
            adj.entry(v1).or_default();
            for &v2 in &lv {
                if v1 != v2 {
                    adj.entry(v1).or_default().insert(v2);
                }
            }
        }
        lit_vars.push(lv);
    }

    let var_cnt = all_vars.len();
    if var_cnt < 2 {
        return None;
    }
    let lit_has_sk: Vec<bool> = cl
        .lits
        .iter()
        .map(|l| lit_has_skolem_or_alias(l, table))
        .collect();

    // Pick minimum-degree candidate variable `min_var` (strictly `< var_cnt - 1`, `deg <= 3`,
    // not inside any Skolem term, and not occurring in a pinned/Skolem literal).
    let mut best_var: Option<(usize, VarId)> = None;
    for &v in &all_vars {
        if skolem_vars.contains(&v) {
            continue;
        }
        let deg = adj.get(&v).map_or(0, BTreeSet::len);
        if deg >= var_cnt - 1 || deg > MAX_SHARED_VARS {
            continue;
        }
        if (0..pinned_prefix).any(|i| lit_vars[i].contains(&v)) {
            continue;
        }
        if (0..clen).any(|i| lit_vars[i].contains(&v) && lit_has_sk[i]) {
            continue;
        }
        if best_var.is_none_or(|(bd, _)| deg < bd) {
            best_var = Some((deg, v));
        }
    }
    let (_, min_var) = best_var?;

    let mut mdv_lits: Vec<FoLit> = Vec::new();
    let mut other_lits: Vec<FoLit> = Vec::new();
    let mut mdv_all_vars: BTreeSet<VarId> = BTreeSet::new();
    let mut other_all_vars: BTreeSet<VarId> = BTreeSet::new();

    for (i, lit) in cl.lits.iter().enumerate() {
        if lit_vars[i].contains(&min_var) {
            mdv_lits.push(lit.clone());
            mdv_all_vars.extend(lit_vars[i].iter().copied());
        } else {
            other_lits.push(lit.clone());
            other_all_vars.extend(lit_vars[i].iter().copied());
        }
    }
    if mdv_lits.len() < 2 || other_lits.len() < 2 {
        return None;
    }
    // Variables strictly local to `mdv_lits` vs shared with `other_lits`.
    let mut shared_vars: Vec<VarId> = Vec::new();
    let mut mdv_vars: Vec<VarId> = Vec::new();
    for v in mdv_all_vars {
        if other_all_vars.contains(&v) {
            shared_vars.push(v);
        } else {
            if skolem_vars.contains(&v) {
                return None;
            }
            mdv_vars.push(v);
        }
    }
    if mdv_vars.is_empty() || shared_vars.len() > MAX_SHARED_VARS {
        return None;
    }

    // Preserve Horn-ness (Vampire `GeneralSplitting` polarity choice):
    // when `mdv_lits` is all-negative and `other_lits` has a positive literal, define
    // `Q_split(X_s) := ¬(∀V_mdv. enc(mdv_lits))` so `comp_cl = +Q_split ∨ mdv_lits` stays
    // definite Horn and `rem_cl = ¬Q_split ∨ other_lits` never gains an extra positive literal!
    let negate_split =
        !mdv_lits.iter().any(|l| l.positive) && other_lits.iter().any(|l| l.positive);
    let raw_proto = table.lower_split_mdv_to_proto(&shared_vars, &mdv_vars, &mdv_lits)?;
    let proto = if negate_split {
        ProtoTerm::Not(Arc::new(raw_proto))
    } else {
        raw_proto
    };
    let param_sorts: Vec<u16> = shared_vars.iter().map(|v| v.sort()).collect();
    let split_sym = table.intern_split_tseitin(param_sorts, proto);
    let split_args: Vec<FoTerm> = shared_vars.iter().map(|&v| FoTerm::Var(v)).collect();
    let split_atom = FoAtom::pred(split_sym, split_args);

    let mut comp_lits = Vec::with_capacity(1 + mdv_lits.len());
    comp_lits.push(FoLit {
        positive: negate_split,
        atom: split_atom.clone(),
    });
    comp_lits.extend(mdv_lits.iter().cloned());

    let mut rem_lits = Vec::with_capacity(1 + other_lits.len());
    rem_lits.push(FoLit {
        positive: !negate_split,
        atom: split_atom,
    });
    rem_lits.extend(other_lits);

    let comp_cl = RawInputClause {
        lits: comp_lits,
        meta: InputClauseMeta {
            source: InputSource::GeneralSplitComp,
            root_source: cl.meta.root_source,
            step: Arc::new(CnfStep::GeneralSplitComp {
                mdv_vars: mdv_vars.clone(),
            }),
            is_conjecture: cl.meta.is_conjecture,
        },
    };
    let rem_cl = RawInputClause {
        lits: rem_lits,
        meta: InputClauseMeta {
            source: cl.meta.source,
            root_source: cl.meta.root_source,
            step: Arc::new(CnfStep::GeneralSplitRem {
                mdv_vars,
                mdv_lits,
                parent_step: Arc::clone(&cl.meta.step),
            }),
            is_conjecture: cl.meta.is_conjecture,
        },
    };
    Some((comp_cl, rem_cl))
}

/// Build an alternative surviving-clause view with choice-free Vampire `GeneralSplitting`
/// applied to wide clauses in `base_surviving`, appending split clauses to `inputs` without
/// mutating the original unsplit clauses (so default `use_general_split == false` strategies
/// remain bit-for-bit untouched while splitting strategies see the decomposed clauses).
/// Returns `Some(split_surviving)` when at least one clause splits, or `None` otherwise.
pub(in crate::engines::superposition) fn build_general_split_view<G: Clone + Ord>(
    inputs: &mut Vec<RawInputClause>,
    base_surviving: &[usize],
    table: &mut SymTable<G>,
    budget: &mut BudgetTracker,
) -> Option<Vec<usize>> {
    let mut total_splits = 0usize;
    let mut split_view: Vec<usize> = Vec::with_capacity(base_surviving.len() + 32);
    let max_clauses = budget.max_clauses();
    for &idx in base_surviving {
        if total_splits >= MAX_TOTAL_SPLITS
            || inputs[idx].lits.len() < MIN_CLAUSE_LITS
            || inputs.len() + 2 > max_clauses
            || table.is_ho_cong_source(inputs[idx].meta.root_source)
            || table.is_ho_type_guard_source(inputs[idx].meta.root_source)
        {
            split_view.push(idx);
            continue;
        }
        if !budget.consume_work(1) {
            split_view.push(idx);
            continue;
        }
        let mut cur = inputs[idx].clone();
        let mut comps: Vec<RawInputClause> = Vec::new();
        let mut splits_here = 0usize;
        while splits_here < MAX_SPLITS_PER_CLAUSE
            && total_splits < MAX_TOTAL_SPLITS
            && inputs.len() + comps.len() + 2 <= max_clauses
        {
            let Some((comp, rem)) = try_split_once(&cur, table) else {
                break;
            };
            if !budget.consume_work(1) {
                break;
            }
            comps.push(comp);
            cur = rem;
            splits_here += 1;
            total_splits += 1;
        }
        if comps.is_empty() {
            split_view.push(idx);
        } else {
            let rem_idx = inputs.len();
            inputs.push(cur);
            split_view.push(rem_idx);
            for comp in comps {
                let comp_idx = inputs.len();
                inputs.push(comp);
                split_view.push(comp_idx);
            }
        }
    }
    (total_splits > 0).then_some(split_view)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engines::superposition::cnf::{clausify_problem, enter_refutation_context};
    use crate::engines::superposition::ordering::{LitSelection, OrderingKind};
    use crate::engines::superposition::reconstruct_clausal::reconstruct_refutation;
    use crate::engines::superposition::search::{saturate_pass, SaturationOutcome, StrategySpec};
    use crate::reconstruct::ProofReconstructor;
    use crate::{PremiseSource, SolverBudget, SolverPremise};
    use felix_core::{check_canonical_core, checked_foundation, CanonicalTerm, CoreType, GlobalTyping};
    use felix_kernel::{replay_derivation, ProofContext};

    #[test]
    fn negated_horn_general_split_replays_dne_through_kernel() {
        let foundation = checked_foundation().expect("foundation");
        let p1 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
        let p2 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p1.clone()));
        let p3 = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(p2.clone()));
        // 1..=4: a,b,c,d:Set; 10: g:Set->Prop; 20: r:Set->Set->Prop; 21: s:Set->Set->Prop; 30: p:Set->Set->Set->Prop
        let gt = GlobalTyping::from_lookup(move |id| match *id {
            1..=4 => Some(CoreType::Set),
            10 => Some(p1.clone()),
            20 | 21 => Some(p2.clone()),
            30 => Some(p3.clone()),
            _ => None,
        });
        let app = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>| {
            CanonicalTerm::App(Arc::new(f), Arc::new(x))
        };
        let app2 = |f: CanonicalTerm<u32>, x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            app(app(f, x), y)
        };
        let app3 = |f: CanonicalTerm<u32>,
                    x: CanonicalTerm<u32>,
                    y: CanonicalTerm<u32>,
                    z: CanonicalTerm<u32>| app(app2(f, x, y), z);
        let not = |x: CanonicalTerm<u32>| CanonicalTerm::Not(Arc::new(x));
        let or = |x: CanonicalTerm<u32>, y: CanonicalTerm<u32>| {
            CanonicalTerm::Or(Arc::new(x), Arc::new(y))
        };
        let fa_s = |b: CanonicalTerm<u32>| CanonicalTerm::Forall(CoreType::Set, Arc::new(b));
        let b0 = CanonicalTerm::Bound(0);
        let b1 = CanonicalTerm::Bound(1);
        let b2 = CanonicalTerm::Bound(2);
        let b3 = CanonicalTerm::Bound(3);

        let a = CanonicalTerm::Global(1);
        let b = CanonicalTerm::Global(2);
        let c = CanonicalTerm::Global(3);
        let d = CanonicalTerm::Global(4);
        let g = CanonicalTerm::Global(10);
        let r = CanonicalTerm::Global(20);
        let s = CanonicalTerm::Global(21);
        let p = CanonicalTerm::Global(30);

        // Unique min-degree variable `X` (`b3`) co-occurs ONLY with `Y` (`b2`) in all-negative
        // literals `[~r(X, Y), ~g(X)]`, while `other_lits` has positive `+p(Y, Z, W)`, forcing
        // `negate_split == true` (`comp_cl = +Q_split(Y) | ~r(X, Y) | ~g(X)`).
        let wide = check_canonical_core(
            &gt,
            &fa_s(fa_s(fa_s(fa_s(or(
                not(app2(r.clone(), b3.clone(), b2.clone())),
                or(
                    not(app(g.clone(), b3)),
                    or(
                        not(app2(s.clone(), b2.clone(), b1.clone())),
                        or(
                            not(app2(r.clone(), b1.clone(), b0.clone())),
                            app3(p.clone(), b2, b1, b0),
                        ),
                    ),
                ),
            ))))),
        )
        .unwrap();
        let facts = [
            wide,
            check_canonical_core(&gt, &app(g, a.clone())).unwrap(),
            check_canonical_core(&gt, &app2(r.clone(), a, b.clone())).unwrap(),
            check_canonical_core(&gt, &app2(s, b.clone(), c.clone())).unwrap(),
            check_canonical_core(&gt, &app2(r, c.clone(), d.clone())).unwrap(),
        ];
        let prems: Vec<_> = facts
            .iter()
            .map(|f| SolverPremise {
                name: "p",
                fact: f,
                source: PremiseSource::Imported,
            })
            .collect();
        let ctx = ProofContext::root(foundation, gt);
        let goal = ctx.scoped_term(&app3(p, b, c, d)).unwrap();
        let (ref_ctx, wrap) = enter_refutation_context(&ctx, &goal).unwrap();
        let mut table = SymTable::new();
        let mut budget = BudgetTracker::new_tier2(SolverBudget::default());
        let (mut inputs, _) = clausify_problem(&ref_ctx, &prems, &mut table, &mut budget).unwrap();
        let base_surv: Vec<usize> = (0..inputs.len()).collect();
        let split_view = build_general_split_view(&mut inputs, &base_surv, &mut table, &mut budget)
            .expect("wide Horn clause must trigger GeneralSplitting");

        // Explicitly assert that `negate_split == true` fired (`+Q_split ∨ mdv_lits`).
        let has_negated_comp = split_view.iter().any(|&idx| {
            let cl = &inputs[idx];
            matches!(cl.meta.source, InputSource::GeneralSplitComp)
                && cl.lits.first().is_some_and(|l| l.positive)
        });
        assert!(
            has_negated_comp,
            "expected Horn-preserving negated GeneralSplitComp (+Q_split)"
        );

        let meta = table.snapshot_meta();
        let spec = StrategySpec::tier1(
            OrderingKind::Kbo,
            LitSelection::Lookahead,
            true,
            true,
            false,
            0,
            20,
            false,
            false,
        );
        let out = saturate_pass(&inputs, &split_view, &[], spec, &meta, &mut budget, 4096);
        let SaturationOutcome::Refuted {
            arena,
            empty_clause,
            ..
        } = out
        else {
            panic!("saturate_pass on negated GeneralSplitting view must refute");
        };
        let mut rec = ProofReconstructor::new(&ctx, &prems, 0, 16_384);
        let pf = reconstruct_refutation(
            empty_clause,
            &arena,
            &ref_ctx,
            &wrap,
            &table,
            &mut rec,
            &mut budget,
        )
        .expect("negated GeneralSplitComp DNE proof must reconstruct cleanly");
        assert!(rec.rejection().is_none());
        let imports: Vec<_> = rec
            .into_used_premises()
            .into_iter()
            .map(|ix| prems[ix].fact.clone())
            .collect();
        let replayed = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &imports,
            ctx.types(),
            ctx.hypotheses(),
            pf.derivation(),
        )
        .expect("negated GeneralSplitComp DNE proof must replay through felix-kernel");
        assert_eq!(replayed.term(), goal.term());
    }
}
