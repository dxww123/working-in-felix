use super::*;

#[derive(Clone)]
struct GuardRule<G> {
    source: FactRef,
    is_local: bool,
    indexed_depth: usize,
    steps: Vec<InterleavedStep>,
    m: usize,
    head: CanonicalTerm<G>,
}

pub(super) struct GuardIndex<G> {
    rules: BTreeMap<G, Vec<GuardRule<G>>>,
    eq_rules: BTreeMap<G, Vec<GuardRule<G>>>,
    exact_prems: BTreeMap<CanonicalTerm<G>, FactRef>,
}

impl<G: Clone + Ord> GuardIndex<G> {
    pub(super) fn build(
        ctx: &ProofContext<G>,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        credit: &mut usize,
    ) -> Self {
        let mut rules: BTreeMap<G, Vec<GuardRule<G>>> = BTreeMap::new();
        let mut eq_rules: BTreeMap<G, Vec<GuardRule<G>>> = BTreeMap::new();
        let mut exact_prems: BTreeMap<CanonicalTerm<G>, FactRef> = BTreeMap::new();
        let base_depth = ctx.types().len();
        let mut index_formula = |source: FactRef, is_local: bool, formula: &CanonicalTerm<G>| {
            let mut steps = Vec::new();
            let mut m = 0usize;
            let mut cur = formula;
            while steps.len() < 16 {
                match cur {
                    CanonicalTerm::Forall(ty, b) if m < 6 => {
                        steps.push(InterleavedStep::Forall(ty.clone()));
                        m += 1;
                        cur = b.as_ref();
                    }
                    CanonicalTerm::Imp(_, b) => {
                        steps.push(InterleavedStep::Imp);
                        cur = b.as_ref();
                    }
                    _ => break,
                }
            }
            let indexed_depth = if is_local { base_depth } else { 0 };
            if m == 0 {
                if !is_local
                    && steps.is_empty()
                    && matches!(
                        cur,
                        CanonicalTerm::App(_, _)
                            | CanonicalTerm::Global(_)
                            | CanonicalTerm::Eq(CoreType::Set | CoreType::Prop, _, _)
                    )
                    && exact_prems.len() < 1024
                {
                    exact_prems.entry(cur.clone()).or_insert(source);
                }
                return;
            }
            match cur {
                CanonicalTerm::App(_, _) => {
                    let CanonicalTerm::Global(g_head) = cur.application_spine().0 else {
                        return;
                    };
                    // Index closed sort-closure premises (including HO `guard_*` axioms) directly
                    // for O(1), 1-`UsePremise`-node exact lookup.
                    if !is_local && exact_prems.len() < 1024 {
                        exact_prems.entry(formula.clone()).or_insert(source);
                    }
                    let mut used = vec![false; m];
                    if triggers::collect_prefix_slots(cur, m, 0, &mut used)
                        && used.iter().all(|&u| u)
                    {
                        let bucket = rules.entry(g_head.clone()).or_default();
                        if bucket.len() < 32 {
                            bucket.push(GuardRule {
                                source,
                                is_local,
                                indexed_depth,
                                steps,
                                m,
                                head: cur.clone(),
                            });
                        }
                    }
                }
                CanonicalTerm::Eq(CoreType::Set | CoreType::Prop, l, r) => {
                    // Index guarded pointwise equations/biconditionals
                    // (`∀x y. g(x) => g(y) => L @ y =/⇔ R @ y`) so `prove_guard_formula`
                    // discharges guarded congruence extensionality antecedents cleanly!
                    if !is_local && exact_prems.len() < 1024 {
                        exact_prems.entry(formula.clone()).or_insert(source);
                    }
                    if m > 5 || (m > 4 && is_guarded_ho_cong_axiom(formula)) {
                        return;
                    }
                    let mut used = vec![false; m];
                    if !triggers::collect_prefix_slots(cur, m, 0, &mut used)
                        || !used.iter().all(|&u| u)
                    {
                        return;
                    }
                    let l_head = match l.application_spine().0 {
                        CanonicalTerm::Global(g) => Some(g.clone()),
                        _ => None,
                    };
                    let r_head = match r.application_spine().0 {
                        CanonicalTerm::Global(g) if l_head.as_ref() != Some(g) => Some(g.clone()),
                        _ => None,
                    };
                    let rule = GuardRule {
                        source,
                        is_local,
                        indexed_depth,
                        steps,
                        m,
                        head: cur.clone(),
                    };
                    if let Some(g) = l_head {
                        let bucket = eq_rules.entry(g).or_default();
                        if bucket.len() < 24 {
                            bucket.push(rule.clone());
                        }
                    }
                    if let Some(g) = r_head {
                        let bucket = eq_rules.entry(g).or_default();
                        if bucket.len() < 24 {
                            bucket.push(rule);
                        }
                    }
                }
                _ => {}
            }
        };
        // Index oldest-first so original stripped local hypotheses are never shadowed by newly
        // pushed `CutLemma`s when `ctx.hypotheses().len() > 64`.
        for (ix, h) in ctx.hypotheses().iter().enumerate().rev().take(256) {
            if !budget.prepay(1, credit) {
                break;
            }
            index_formula(hyp_ref(ctx, ix), true, h.term());
        }
        let mut conn_prems: Vec<(u8, usize)> = Vec::new();
        for ix in 0..round.embedded_premises.len() {
            let src = FactRef::Premise(ix);
            if !round.is_connected(src) {
                continue;
            }
            if !budget.prepay(1, credit) {
                break;
            }
            conn_prems.push((fact_sine_level(src, &round.prem_levels), ix));
        }
        conn_prems.sort_unstable();
        for (_, ix) in conn_prems {
            if !budget.prepay(1, credit) {
                break;
            }
            index_formula(FactRef::Premise(ix), false, &round.embedded_premises[ix]);
        }
        Self {
            rules,
            eq_rules,
            exact_prems,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn try_apply_guard_rule<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &CanonicalTerm<G>,
    r: &GuardRule<G>,
    extra_binders: usize,
    pushed_hyps: usize,
    gidx: &GuardIndex<G>,
    depth: usize,
    budget: &mut BudgetTracker,
    credit: &mut usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<Option<BuiltProof<G>>, ReconstructError> {
    if !budget.prepay(2, credit) {
        return Ok(None);
    }
    // Shift ambient free de Bruijn indices (`>= r.m`) on local rules by the exact binder
    // depth delta since the rule was indexed so rules match cleanly under arbitrary `Forall`s.
    let shift = if r.is_local {
        ctx.types().len().saturating_sub(r.indexed_depth)
    } else {
        0
    };
    let shifted_pat;
    let pat_ref = if shift > 0 {
        shifted_pat = felix_core::shift_canonical(shift, r.m, &r.head);
        &shifted_pat
    } else {
        &r.head
    };
    let mut bindings = vec![None; r.m];
    let Some(ok) = triggers::match_metered(
        pat_ref,
        target,
        r.m,
        0,
        0,
        &mut bindings,
        &mut |n| budget.prepay(n, credit).then_some(()),
    ) else {
        return Ok(None);
    };
    if !ok || bindings.iter().any(Option::is_none) {
        return Ok(None);
    }
    let args: Vec<CanonicalTerm<G>> = bindings.into_iter().map(Option::unwrap).collect();
    let mut sub_rec = rec.clone();
    let mut pf = materialize_fact(r.source, ctx, &mut sub_rec)?;
    let mut arg_i = 0usize;
    for st in &r.steps {
        match st {
            InterleavedStep::Forall(expected_ty) => {
                let Ok(a_sc) = ctx.scoped_term(&args[arg_i]) else {
                    return Ok(None);
                };
                if a_sc.core_type() != expected_ty {
                    return Ok(None);
                }
                pf = sub_rec.prove_forall_elim(pf, a_sc)?;
                arg_i += 1;
            }
            InterleavedStep::Imp => {
                let CanonicalTerm::Imp(ant, _) = pf.statement().term() else {
                    return Ok(None);
                };
                let raw_ant = ant.as_ref().clone();
                let ant_t =
                    beta_norm_checked(&raw_ant, budget).unwrap_or_else(|| raw_ant.clone());
                match prove_guard_formula_inner(
                    ctx,
                    &ant_t,
                    extra_binders,
                    pushed_hyps,
                    gidx,
                    depth - 1,
                    budget,
                    credit,
                    &mut sub_rec,
                )? {
                    Some(mut ant_pf) => {
                        if ant_t != raw_ant {
                            let Ok(raw_sc) = ctx.scoped_term(&raw_ant) else {
                                return Ok(None);
                            };
                            match sub_rec.prove_convert_in(ctx, ant_pf, &raw_sc) {
                                Ok(conv) => ant_pf = conv,
                                Err(e) if e.reason().is_rejected() => return Err(e),
                                Err(_) => return Ok(None),
                            }
                        }
                        pf = sub_rec.prove_imp_elim(pf, ant_pf)?;
                    }
                    None => return Ok(None),
                }
            }
        }
    }
    if pf.statement().term() == target {
        *rec = sub_rec;
        Ok(Some(pf))
    } else if let (Some(pf_n), Some(tgt_n)) = (
        beta_norm_checked(pf.statement().term(), budget),
        beta_norm_checked(target, budget),
    ) {
        if pf_n == tgt_n {
            let Ok(tgt_sc) = ctx.scoped_term(target) else {
                return Ok(None);
            };
            match sub_rec.prove_convert_in(ctx, pf, &tgt_sc) {
                Ok(conv) => {
                    *rec = sub_rec;
                    Ok(Some(conv))
                }
                Err(e) if e.reason().is_rejected() => Err(e),
                Err(_) => Ok(None),
            }
        } else {
            Ok(None)
        }
    } else {
        Ok(None)
    }
}

/// 1-step `ForallElim` backchaining over newly pushed local quantified guard hypotheses
/// (`0..pushed_hyps` introduced under `Forall`/`Imp` binders inside `prove_guard_formula`,
/// e.g. `∀x. g_s0(x) => g_s1(f @ x)` or `∀x. g_s0(x) => (P @ x <=> Q @ x)`).
#[allow(clippy::too_many_arguments)]
fn try_pushed_local_guard_hyps<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &CanonicalTerm<G>,
    flipped: Option<&CanonicalTerm<G>>,
    new_hyps: usize,
    extra_binders: usize,
    pushed_hyps: usize,
    gidx: &GuardIndex<G>,
    depth: usize,
    budget: &mut BudgetTracker,
    credit: &mut usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<Option<BuiltProof<G>>, ReconstructError> {
    if new_hyps == 0 {
        return Ok(None);
    }
    let cur_depth = ctx.types().len();
    let target_app_head = match target {
        CanonicalTerm::App(_, _) => match target.application_spine().0 {
            CanonicalTerm::Global(g) => Some(g),
            _ => None,
        },
        _ => None,
    };
    let target_eq_ty = match target {
        CanonicalTerm::Eq(ty @ (CoreType::Set | CoreType::Prop), _, _) => Some(ty),
        _ => None,
    };
    for ix in 0..new_hyps {
        if !budget.prepay(1, credit) {
            return Ok(None);
        }
        let h_term = ctx.hypotheses()[ix].term();
        let mut steps = Vec::new();
        let mut m = 0usize;
        let mut cur = h_term;
        while steps.len() < 12 {
            match cur {
                CanonicalTerm::Forall(ty, b) if m < 4 => {
                    steps.push(InterleavedStep::Forall(ty.clone()));
                    m += 1;
                    cur = b.as_ref();
                }
                CanonicalTerm::Imp(_, b) => {
                    steps.push(InterleavedStep::Imp);
                    cur = b.as_ref();
                }
                _ => break,
            }
        }
        if m == 0 {
            continue;
        }
        let head_ok = if let Some(tg) = target_app_head {
            matches!(cur, CanonicalTerm::App(_, _))
                && matches!(cur.application_spine().0, CanonicalTerm::Global(g) if g == tg)
        } else if let Some(tty) = target_eq_ty {
            matches!(cur, CanonicalTerm::Eq(cty, _, _) if cty == tty)
        } else {
            false
        };
        if !head_ok {
            continue;
        }
        let mut used = vec![false; m];
        if !triggers::collect_prefix_slots(cur, m, 0, &mut used) || !used.iter().all(|&u| u) {
            continue;
        }
        let rule = GuardRule {
            source: hyp_ref(ctx, ix),
            is_local: true,
            indexed_depth: cur_depth,
            steps,
            m,
            head: cur.clone(),
        };
        if let Some(pf) = try_apply_guard_rule(
            ctx,
            target,
            &rule,
            extra_binders,
            pushed_hyps,
            gidx,
            depth,
            budget,
            credit,
            rec,
        )? {
            return Ok(Some(pf));
        }
        if let Some(fl) = flipped {
            let mut sub_rec = rec.clone();
            if let Some(pf_flip) = try_apply_guard_rule(
                ctx,
                fl,
                &rule,
                extra_binders,
                pushed_hyps,
                gidx,
                depth,
                budget,
                credit,
                &mut sub_rec,
            )? {
                let sym = sub_rec.prove_symm_in(ctx, pf_flip)?;
                *rec = sub_rec;
                return Ok(Some(sym));
            }
        }
    }
    Ok(None)
}

/// Depth-bounded kernel-verified proof of a guard/sort-closure antecedent `target`
/// (supporting direct hyps/premises, depth-2 `And` conjunctions, arbitrary-`CoreType`
/// quantified sort/HO guards, leading `Imp` peeling, pushed local quantified guards,
/// bounded local equality congruence, and depth-2 Horn guard backchaining).
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_guard_formula<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &CanonicalTerm<G>,
    extra_binders: usize,
    gidx: &GuardIndex<G>,
    depth: usize,
    budget: &mut BudgetTracker,
    credit: &mut usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<Option<BuiltProof<G>>, ReconstructError> {
    prove_guard_formula_inner(ctx, target, extra_binders, 0, gidx, depth, budget, credit, rec)
}

#[allow(clippy::too_many_arguments)]
fn prove_guard_formula_inner<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    target: &CanonicalTerm<G>,
    extra_binders: usize,
    pushed_hyps: usize,
    gidx: &GuardIndex<G>,
    depth: usize,
    budget: &mut BudgetTracker,
    credit: &mut usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<Option<BuiltProof<G>>, ReconstructError> {
    if !budget.prepay(1, credit) {
        return Ok(None);
    }
    if let Some(ix) = ctx.hypotheses().iter().position(|h| h.term() == target) {
        return rec.use_hypothesis_in(ctx, ix).map(Some);
    }
    if let Some(&fref) = gidx.exact_prems.get(target) {
        return materialize_fact(fref, ctx, rec).map(Some);
    }
    if depth == 0 {
        return Ok(None);
    }
    if let CanonicalTerm::And(a, b) = target {
        let mut sub_rec = rec.clone();
        if let Some(pa) = prove_guard_formula_inner(
            ctx,
            a,
            extra_binders,
            pushed_hyps,
            gidx,
            depth - 1,
            budget,
            credit,
            &mut sub_rec,
        )? {
            if let Some(pb) = prove_guard_formula_inner(
                ctx,
                b,
                extra_binders,
                pushed_hyps,
                gidx,
                depth - 1,
                budget,
                credit,
                &mut sub_rec,
            )? {
                let pf = sub_rec.prove_and_intro(pa, pb)?;
                *rec = sub_rec;
                return Ok(Some(pf));
            }
        }
        return Ok(None);
    }
    // Quantified sort/HO guard `∀x:T. body` (arbitrary `CoreType`), capped at `extra_binders < 6`.
    if extra_binders < 6 {
        if let CanonicalTerm::Forall(ty, fb) = target {
            if !budget.prepay(ctx.hypotheses().len().max(2), credit) {
                return Ok(None);
            }
            let ext_b = ctx.extend_binder(ty.clone());
            let mut sub_rec = rec.clone();
            if let Some(body_pf) = prove_guard_formula_inner(
                &ext_b,
                fb,
                extra_binders + 1,
                pushed_hyps,
                gidx,
                depth,
                budget,
                credit,
                &mut sub_rec,
            )? {
                let fa_pf = sub_rec.prove_forall_intro_in(ctx, ty.clone(), body_pf)?;
                *rec = sub_rec;
                return Ok(Some(fa_pf));
            }
            return Ok(None);
        }
    }
    // Direct implication peeling `A_1 => ... => A_k => body` (globally capped at 6 total peeled
    // `Imp` hypotheses across recursive calls, without changing `extra_binders`!).
    const MAX_PUSHED_GUARD_HYPS: usize = 6;
    if pushed_hyps < MAX_PUSHED_GUARD_HYPS && matches!(target, CanonicalTerm::Imp(_, _)) {
        let mut ants: Vec<ScopedCheckedCore<G>> = Vec::new();
        let mut cur_ctx = ctx.clone();
        let mut cur_t = target;
        while let CanonicalTerm::Imp(ant, body) = cur_t {
            if pushed_hyps + ants.len() >= MAX_PUSHED_GUARD_HYPS {
                break;
            }
            if !budget.prepay(cur_ctx.hypotheses().len().max(2), credit) {
                return Ok(None);
            }
            let Ok(ant_sc) = cur_ctx.scoped_term(ant) else {
                return Ok(None);
            };
            cur_ctx = cur_ctx.extend_hypothesis(ant_sc.clone());
            ants.push(ant_sc);
            cur_t = body.as_ref();
        }
        if !ants.is_empty() {
            let next_pushed = pushed_hyps + ants.len();
            let mut sub_rec = rec.clone();
            if let Some(mut body_pf) = prove_guard_formula_inner(
                &cur_ctx,
                cur_t,
                extra_binders,
                next_pushed,
                gidx,
                depth,
                budget,
                credit,
                &mut sub_rec,
            )? {
                for ant_sc in ants.into_iter().rev() {
                    body_pf = sub_rec.prove_imp_intro(ant_sc, body_pf)?;
                }
                *rec = sub_rec;
                return Ok(Some(body_pf));
            }
            return Ok(None);
        }
    }
    let new_hyps = pushed_hyps.min(ctx.hypotheses().len()).min(12);
    if let CanonicalTerm::Eq(ty @ (CoreType::Set | CoreType::Prop), l, r) = target {
        if l == r {
            if let Ok(l_sc) = ctx.scoped_term(l) {
                return rec.prove_refl(&l_sc).map(Some);
            }
            return Ok(None);
        }
        let flipped = CanonicalTerm::Eq(ty.clone(), Arc::clone(r), Arc::clone(l));
        if let Some(ix) = ctx.hypotheses().iter().position(|h| h.term() == &flipped) {
            let mut sub_rec = rec.clone();
            let pf = sub_rec.use_hypothesis_in(ctx, ix)?;
            let sym = sub_rec.prove_symm_in(ctx, pf)?;
            *rec = sub_rec;
            return Ok(Some(sym));
        }
        if let Some(&fref) = gidx.exact_prems.get(&flipped) {
            let mut sub_rec = rec.clone();
            let pf = materialize_fact(fref, ctx, &mut sub_rec)?;
            let sym = sub_rec.prove_symm_in(ctx, pf)?;
            *rec = sub_rec;
            return Ok(Some(sym));
        }
        if let Some(pf) = try_pushed_local_guard_hyps(
            ctx,
            target,
            Some(&flipped),
            new_hyps,
            extra_binders,
            pushed_hyps,
            gidx,
            depth,
            budget,
            credit,
            rec,
        )? {
            return Ok(Some(pf));
        }
        let mut keys: [Option<&G>; 2] = [None, None];
        let mut nkeys = 0usize;
        if let CanonicalTerm::Global(g) = l.application_spine().0 {
            keys[nkeys] = Some(g);
            nkeys += 1;
        }
        if let CanonicalTerm::Global(g) = r.application_spine().0 {
            if keys[0] != Some(g) {
                keys[nkeys] = Some(g);
                nkeys += 1;
            }
        }
        let mut tried_sources: Vec<FactRef> = Vec::new();
        for key in keys[..nkeys].iter().flatten() {
            if let Some(cands) = gidx.eq_rules.get(*key) {
                for rule in cands {
                    if tried_sources.contains(&rule.source) {
                        continue;
                    }
                    tried_sources.push(rule.source);
                    if let Some(pf) = try_apply_guard_rule(
                        ctx,
                        target,
                        rule,
                        extra_binders,
                        pushed_hyps,
                        gidx,
                        depth,
                        budget,
                        credit,
                        rec,
                    )? {
                        return Ok(Some(pf));
                    }
                    let mut sub_rec = rec.clone();
                    if let Some(pf_flip) = try_apply_guard_rule(
                        ctx,
                        &flipped,
                        rule,
                        extra_binders,
                        pushed_hyps,
                        gidx,
                        depth,
                        budget,
                        credit,
                        &mut sub_rec,
                    )? {
                        let sym = sub_rec.prove_symm_in(ctx, pf_flip)?;
                        *rec = sub_rec;
                        return Ok(Some(sym));
                    }
                }
            }
        }
        // Bounded local equality congruence when newly pushed hypotheses contain an equality
        // (e.g. `∀x y. g(x) => g(y) => x = y => (P x <=> P y)` from Coq `Proper(respectful(=, <=>))`).
        if new_hyps > 0
            && ctx.hypotheses()[..new_hyps]
                .iter()
                .any(|h| matches!(h.term(), CanonicalTerm::Eq(_, _, _)))
        {
            if let Ok(tgt_sc) = ctx.scoped_term(target) {
                let mut sub_rec = rec.clone();
                let cc_res = budget.run_capped(64, |sub_b| {
                    crate::engines::congruence::solve_local_hyps_only(
                        ctx,
                        &tgt_sc,
                        new_hyps,
                        sub_b,
                        &mut sub_rec,
                    )
                });
                match cc_res {
                    EngineResult::Proved { proof, .. } => {
                        *rec = sub_rec;
                        return Ok(Some(proof));
                    }
                    EngineResult::Incomplete {
                        reason: IncompleteReason::Rejected(why),
                        ..
                    } => return Err(ReconstructError::Rejected(why)),
                    EngineResult::Incomplete { .. } => {}
                }
            }
        }
        return Ok(None);
    }
    let CanonicalTerm::App(_, _) = target else {
        return Ok(None);
    };
    let CanonicalTerm::Global(g_head) = target.application_spine().0 else {
        return Ok(None);
    };
    if let Some(pf) = try_pushed_local_guard_hyps(
        ctx,
        target,
        None,
        new_hyps,
        extra_binders,
        pushed_hyps,
        gidx,
        depth,
        budget,
        credit,
        rec,
    )? {
        return Ok(Some(pf));
    }
    let Some(cands) = gidx.rules.get(g_head) else {
        return Ok(None);
    };
    for r in cands {
        if let Some(pf) = try_apply_guard_rule(
            ctx,
            target,
            r,
            extra_binders,
            pushed_hyps,
            gidx,
            depth,
            budget,
            credit,
            rec,
        )? {
            return Ok(Some(pf));
        }
    }
    Ok(None)
}

/// Eagerly discharge proved leading `Imp(ant, rest)` antecedents (including vacuous/guarded
/// outer `Forall(Set, ...)` wrappers, quantified sort-closure guards `∀x:Set. g(x) => g'(op x)`,
/// and leading proved conjuncts of `(A & B) => C` -> `B => C`) so instantiated HO axioms enter
/// Superposition without dead Skolemized guard bloat!
pub(super) fn discharge_leading_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    pf: BuiltProof<G>,
    gidx: &GuardIndex<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    discharge_leading_guards_inner(ctx, pf, 0, gidx, budget, credit, rec)
}

fn discharge_leading_guards_inner<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    mut pf: BuiltProof<G>,
    extra_binders: usize,
    gidx: &GuardIndex<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
    rec: &mut ProofReconstructor<'_, G>,
) -> Result<BuiltProof<G>, ReconstructError> {
    for _ in 0..32 {
        match pf.statement().term() {
            CanonicalTerm::Forall(CoreType::Set, body) => {
                // 1a. Vacuous `∀x:Set. body` (`Bound(0) ∉ fv(body)`): eliminate in 1 kernel step
                //     using `Empty : Set` (e.g. Metamath `aeltsk2g_thm` after `XV := λ_. ccvv`).
                if unshift_canonical(body, 1, 0).is_some() {
                    if !budget.prepay(1, credit) {
                        break;
                    }
                    let mut step_rec = rec.clone();
                    if let Ok(empty_sc) =
                        ctx.scoped_term(&CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty))
                    {
                        match step_rec.prove_forall_elim(pf.clone(), empty_sc) {
                            Ok(next_pf) => {
                                *rec = step_rec;
                                pf = next_pf;
                                continue;
                            }
                            Err(e) if e.reason().is_rejected() => return Err(e),
                            Err(_) => break,
                        }
                    }
                    break;
                }
                // 1b. Non-vacuous `∀x:Set. guard => rest`: bind `pf` via local hypothesis + `Cut`
                //     so it shifts cleanly across `extend_binder(Set)`, discharge proved leading
                //     guards under `x`, and re-close with `ForallIntro` + `ImpIntro` + `ImpElim`.
                if extra_binders < 2
                    && matches!(
                        body.as_ref(),
                        CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(CoreType::Set, _)
                    )
                {
                    if !budget.prepay(ctx.hypotheses().len().max(2), credit) {
                        break;
                    }
                    let pf_sc = pf.statement().clone();
                    let ctx_h = ctx.extend_hypothesis(pf_sc.clone());
                    let ext_b = ctx_h.extend_binder(CoreType::Set);
                    let mut step_rec = rec.clone();
                    let h0_pf = match step_rec.use_hypothesis_in(&ext_b, 0) {
                        Ok(p) => p,
                        Err(e) if e.reason().is_rejected() => return Err(e),
                        Err(_) => break,
                    };
                    let Ok(b0_sc) = ext_b.scoped_term(&CanonicalTerm::Bound(0)) else {
                        break;
                    };
                    let inner_pf = match step_rec.prove_forall_elim(h0_pf, b0_sc) {
                        Ok(p) => p,
                        Err(e) if e.reason().is_rejected() => return Err(e),
                        Err(_) => break,
                    };
                    let orig_inner = inner_pf.statement().term().clone();
                    let reduced = match discharge_leading_guards_inner(
                        &ext_b,
                        inner_pf,
                        extra_binders + 1,
                        gidx,
                        budget,
                        credit,
                        &mut step_rec,
                    ) {
                        Ok(p) => p,
                        Err(e) if e.reason().is_rejected() => return Err(e),
                        Err(_) => break,
                    };
                    if reduced.statement().term() != &orig_inner {
                        let now_vacuous =
                            unshift_canonical(reduced.statement().term(), 1, 0).is_some();
                        let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                            let fa_pf =
                                step_rec.prove_forall_intro_in(&ctx_h, CoreType::Set, reduced)?;
                            let imp_pf = step_rec.prove_imp_intro(pf_sc, fa_pf)?;
                            step_rec.prove_imp_elim(imp_pf, pf.clone())
                        })();
                        match res {
                            Ok(next_pf) => {
                                *rec = step_rec;
                                pf = next_pf;
                                if now_vacuous {
                                    continue;
                                }
                            }
                            Err(e) if e.reason().is_rejected() => return Err(e),
                            Err(_) => {}
                        }
                    }
                }
                break;
            }
            CanonicalTerm::Imp(ant, _) => {
                let ant_t = ant.as_ref().clone();
                // 1. Try discharging the entire antecedent `ant_t` directly.
                let mut step_rec = rec.clone();
                match prove_guard_formula(
                    ctx,
                    &ant_t,
                    extra_binders,
                    gidx,
                    2,
                    budget,
                    credit,
                    &mut step_rec,
                ) {
                    Ok(Some(ant_pf)) => match step_rec.prove_imp_elim(pf.clone(), ant_pf) {
                        Ok(next_pf) => {
                            *rec = step_rec;
                            pf = next_pf;
                            continue;
                        }
                        Err(e) if e.reason().is_rejected() => return Err(e),
                        Err(_) => break,
                    },
                    Ok(None) => {}
                    Err(e) if e.reason().is_rejected() => return Err(e),
                    Err(_) => break,
                }
                // 2. If `ant_t = And(a, b)`, try shedding a proved left or right conjunct:
                //    `(A & B) => C` with `⊢ A` simplifies cleanly to `B => C` (6 pure ND steps)!
                if let CanonicalTerm::And(a, b) = &ant_t {
                    let mut shed = false;
                    for (proved_side, keep_side, proved_is_left) in [
                        (a.as_ref(), b.as_ref(), true),
                        (b.as_ref(), a.as_ref(), false),
                    ] {
                        let mut step_rec = rec.clone();
                        match prove_guard_formula(
                            ctx,
                            proved_side,
                            extra_binders,
                            gidx,
                            2,
                            budget,
                            credit,
                            &mut step_rec,
                        ) {
                            Ok(Some(side_pf)) => {
                                if let Ok(keep_sc) = ctx.scoped_term(keep_side) {
                                    let ext = ctx.extend_hypothesis(keep_sc.clone());
                                    let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                        let k_pf = step_rec.use_hypothesis_in(&ext, 0)?;
                                        let s_weak = side_pf.weaken_hypotheses(1);
                                        let conj_pf = if proved_is_left {
                                            step_rec.prove_and_intro(s_weak, k_pf)?
                                        } else {
                                            step_rec.prove_and_intro(k_pf, s_weak)?
                                        };
                                        let c_pf = step_rec
                                            .prove_imp_elim(pf.weaken_hypotheses(1), conj_pf)?;
                                        step_rec.prove_imp_intro(keep_sc, c_pf)
                                    })();
                                    match res {
                                        Ok(next_pf) => {
                                            *rec = step_rec;
                                            pf = next_pf;
                                            shed = true;
                                            break;
                                        }
                                        Err(e) if e.reason().is_rejected() => return Err(e),
                                        Err(_) => {}
                                    }
                                }
                            }
                            Ok(None) => {}
                            Err(e) if e.reason().is_rejected() => return Err(e),
                            Err(_) => break,
                        }
                    }
                    if shed {
                        continue;
                    }
                }
                break;
            }
            _ => break,
        }
    }
    Ok(pf)
}

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn instantiate_guarded(
        &mut self,
        round: &Round<G>,
        rules: Rules<G>,
        cands: &Candidates<G>,
        trigger_index: Option<&occurrences::Index<'_, G, usize>>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 3b0: Forward-chaining fixpoint for guarded higher-order Horn rules (1..=24 HO/Set
        // params, e.g. Isabelle/Coq typeclass & locale hierarchies like `semigroup_add -> ... ->
        // semiring_bit_operations`) so derived atomic predicates feed downstream triggers!
        let max_total = max_ho_instances_total(budget);
        if self.total_ho_instances < max_total {
            self.instantiate_ho_horn_chain(round, budget, reconstructor);
        }
        // Step 3b+: Trigger-guided instantiation of interleaved `Forall`/`Imp` higher-order axioms
        // (e.g., `∀x:Set. g(x) => ∀F:HO. G(F) => ...` or `P => Q => ∀F:HO. ...`), keeping leading
        // `Set` binders universally quantified while instantiating all inner HO quantifiers.
        if !rules.interleaved_ho.is_empty() && self.total_ho_instances < max_total {
            if let Some(index) = trigger_index {
                self.instantiate_interleaved_ho(
                    round,
                    &rules.interleaved_ho,
                    cands,
                    index,
                    budget,
                    reconstructor,
                );
            }
        }
        // Step 3b++: Ground-instantiation of guarded FO-argument biconditional definitions in
        // local hypotheses (`∀x_1:Set. G_1 => ... => (LHS <=> RHS)` where `RHS` exposes HO terms
        // like `tendsto(...)` or lambdas), proving guards via bounded depth-2 guard chaining.
        if self.total_ho_instances < max_total {
            if let Some(index) = trigger_index {
                self.instantiate_guarded_fo_biconds(round, cands, index, budget, reconstructor);
            }
        }

        // Step 3b: Instantiate guarded higher-order universals of shape
        // `cond => ∀P:HO. body` or `∀x:Set. cond(x) => ∀P:HO. body`
        // (commonly exposed by unfolding recursive/inductive definitions under `∀x:Set`).
        if self.total_ho_instances < max_total {
            for gf in rules.guarded_facts {
                if self.total_ho_instances >= max_total {
                    break;
                }
                let mut combos: Vec<Vec<CanonicalTerm<G>>> = vec![Vec::new()];
                for ty in &gf.prefix_types {
                    let mut ordered: Vec<CanonicalTerm<G>> = Vec::new();
                    if *ty == cands.set_to_prop_ty {
                        // Reserve 2 leading slots for named concrete predicates (`Global`/`Bound`)
                        // so synthetic induction lambdas never starve non-inductive guarded facts.
                        if let Some(ty_cands) = cands.by_ty.get(ty) {
                            for c in ty_cands
                                .iter()
                                .filter(|c| {
                                    matches!(c, CanonicalTerm::Global(_) | CanonicalTerm::Bound(_))
                                })
                                .take(2)
                            {
                                if !ordered.contains(c) {
                                    ordered.push(c.clone());
                                }
                            }
                        }
                        for lam in cands
                            .ground_guarded_pred_lams
                            .iter()
                            .take(3)
                            .chain(cands.gen_ind_lams.iter().take(2))
                            .chain(cands.goal_pred_lams.iter().take(2))
                            .chain(cands.exhaustion_lams.iter().take(1))
                            .chain(cands.neg_pred_lams.iter().take(1))
                        {
                            if !ordered.contains(lam) {
                                ordered.push(lam.clone());
                            }
                        }
                    } else if *ty == cands.set_set_prop_ty {
                        for lam in cands.goal_rel_lams.iter().take(4) {
                            if !ordered.contains(lam) {
                                ordered.push(lam.clone());
                            }
                        }
                    }
                    if let Some(cands) = cands.by_ty.get(ty) {
                        for c in cands {
                            if !ordered.contains(c) {
                                ordered.push(c.clone());
                            }
                        }
                    }
                    if ordered.is_empty() {
                        combos.clear();
                        break;
                    }
                    let limit = if *ty == CoreType::Set {
                        3
                    } else if *ty == cands.set_to_prop_ty {
                        10
                    } else {
                        6
                    };
                    let combo_cap = if *ty == cands.set_to_prop_ty { 12 } else { 8 };
                    let mut next = Vec::new();
                    for prefix in &combos {
                        for c in ordered.iter().take(limit) {
                            let mut v = prefix.clone();
                            v.push(c.clone());
                            next.push(v);
                            if next.len() >= combo_cap {
                                break;
                            }
                        }
                        if next.len() >= combo_cap {
                            break;
                        }
                    }
                    combos = next;
                }
                for args in combos {
                    if self.total_ho_instances >= max_total || reconstructor.rejection().is_some() {
                        break;
                    }
                    if !budget.consume_work(2) {
                        break;
                    }
                    let mut trial_rec = reconstructor.clone();
                    let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                        let base_ctx = if gf.has_set_binder {
                            self.work_ctx.extend_binder(CoreType::Set)
                        } else {
                            self.work_ctx.clone()
                        };
                        let cond_sc = base_ctx
                            .scoped_term(&gf.cond)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        let ext_h = base_ctx.extend_hypothesis(cond_sc.clone());
                        let mut pf = materialize_fact(gf.source, &ext_h, &mut trial_rec)?;
                        if gf.has_set_binder {
                            let x_sc = ext_h
                                .scoped_term(&CanonicalTerm::Bound(0))
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            pf = trial_rec.prove_forall_elim(pf, x_sc)?;
                        }
                        let c_pf = trial_rec.use_hypothesis_in(&ext_h, 0)?;
                        pf = trial_rec.prove_imp_elim(pf, c_pf)?;
                        for a in &args {
                            let a_in_ext = if gf.has_set_binder {
                                felix_core::shift_canonical(1, 0, a)
                            } else {
                                a.clone()
                            };
                            let a_sc = ext_h
                                .scoped_term(&a_in_ext)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            pf = trial_rec.prove_forall_elim(pf, a_sc)?;
                        }
                        let raw_t = pf.statement().term().clone();
                        let norm_t = beta_norm(&raw_t, budget);
                        if norm_t != raw_t {
                            let norm_sc = ext_h
                                .scoped_term(&norm_t)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            pf = trial_rec.prove_convert_in(&ext_h, pf, &norm_sc)?;
                        }
                        // Discharge any leading implication premise already present in `ext_h`
                        // (e.g., `∀x:Set. in(x, c1) => H0 => D(x)` with `H0` already a hypothesis).
                        for _ in 0..3 {
                            let ant_match =
                                if let CanonicalTerm::Imp(ant, _) = pf.statement().term() {
                                    ext_h
                                        .hypotheses()
                                        .iter()
                                        .position(|h| h.term() == ant.as_ref())
                                } else {
                                    None
                                };
                            let Some(ant_ix) = ant_match else {
                                break;
                            };
                            let ant_pf = trial_rec.use_hypothesis_in(&ext_h, ant_ix)?;
                            pf = trial_rec.prove_imp_elim(pf, ant_pf)?;
                        }
                        let imp_pf = trial_rec.prove_imp_intro(cond_sc, pf)?;
                        if gf.has_set_binder {
                            trial_rec.prove_forall_intro_in(&self.work_ctx, CoreType::Set, imp_pf)
                        } else {
                            Ok(imp_pf)
                        }
                    })();
                    if let Ok(inst_pf) = res {
                        let extra_w = term_size_bounded(inst_pf.statement().term(), 512) / 64;
                        if extra_w > 0 && !budget.consume_work(extra_w) {
                            break;
                        }
                        let stmt_t = inst_pf.statement().term().clone();
                        if !self.known_hyps.contains(&stmt_t)
                            && self.derived_instances.insert(stmt_t.clone())
                        {
                            *reconstructor = trial_rec;
                            if let FactRef::Premise(p_ix) = gf.source {
                                self.instantiated_ho_premises.insert(p_ix);
                            }
                            let stmt = inst_pf.statement().clone();
                            self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                            self.wrappers
                                .push(HoWrapper::CutLemma { stmt, pf: inst_pf });
                            self.known_hyps.insert(stmt_t);
                            self.total_ho_instances += 1;
                            self.progress = true;
                        }
                    }
                }
            }
        }
    }

    fn instantiate_ho_horn_chain(
        &mut self,
        round: &Round<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        enum HoHornStep {
            Forall(CoreType),
            Guard,
            PremiseAtom(usize),
        }
        struct HoHornRule<G> {
            source: FactRef,
            level: u8,
            steps: Vec<HoHornStep>,
            k: usize,
            body_atoms: Vec<(G, CanonicalTerm<G>)>,
            concl_head: G,
        }
        let is_unary_global_on_b0 = |t: &CanonicalTerm<G>| -> bool {
            matches!(
                t,
                CanonicalTerm::App(f, a)
                    if matches!(f.as_ref(), CanonicalTerm::Global(_))
                        && matches!(a.as_ref(), CanonicalTerm::Bound(0))
            )
        };
        let extract_ho_horn =
            |source: FactRef, level: u8, formula: &CanonicalTerm<G>| -> Option<HoHornRule<G>> {
                enum RawStep<'a, G> {
                    Forall(CoreType),
                    Imp(&'a CanonicalTerm<G>, usize),
                }
                let mut raw: Vec<RawStep<'_, G>> = Vec::new();
                let mut cur = formula;
                let mut k = 0usize;
                let mut has_ho = false;
                while raw.len() < 64 {
                    match cur {
                        CanonicalTerm::Forall(ty, b) if k < 24 => {
                            if *ty != CoreType::Set {
                                has_ho = true;
                            }
                            raw.push(RawStep::Forall(ty.clone()));
                            k += 1;
                            cur = b.as_ref();
                        }
                        CanonicalTerm::Imp(ant, b) => {
                            raw.push(RawStep::Imp(ant.as_ref(), k));
                            cur = b.as_ref();
                        }
                        _ => break,
                    }
                }
                if k == 0 || !has_ho {
                    return None;
                }
                let CanonicalTerm::App(_, _) = cur else {
                    return None;
                };
                let (concl_head_term, concl_args) = cur.application_spine();
                let CanonicalTerm::Global(concl_head) = concl_head_term else {
                    return None;
                };
                let mut concl_used = vec![false; k];
                if !triggers::collect_prefix_slots(cur, k, 0, &mut concl_used) {
                    return None;
                }
                let mut steps: Vec<HoHornStep> = Vec::with_capacity(raw.len());
                let mut body_atoms: Vec<(G, CanonicalTerm<G>)> = Vec::new();
                for (si, rstep) in raw.iter().enumerate() {
                    match rstep {
                        RawStep::Forall(ty) => steps.push(HoHornStep::Forall(ty.clone())),
                        RawStep::Imp(ant, d_i) => {
                            let prev_is_set_forall = si > 0
                                && matches!(&raw[si - 1], RawStep::Forall(CoreType::Set));
                            if matches!(ant, CanonicalTerm::Forall(CoreType::Set, _))
                                || (prev_is_set_forall && is_unary_global_on_b0(ant))
                            {
                                steps.push(HoHornStep::Guard);
                            } else if matches!(ant, CanonicalTerm::App(_, _)) {
                                let CanonicalTerm::Global(h) = ant.application_spine().0 else {
                                    return None;
                                };
                                if body_atoms.len() >= 6 {
                                    return None;
                                }
                                let mut u = vec![false; *d_i];
                                if !triggers::collect_prefix_slots(ant, *d_i, 0, &mut u) {
                                    return None;
                                }
                                let at_k = if *d_i < k {
                                    felix_core::shift_canonical(k - *d_i, 0, ant)
                                } else {
                                    (*ant).clone()
                                };
                                let idx = body_atoms.len();
                                body_atoms.push((h.clone(), at_k));
                                steps.push(HoHornStep::PremiseAtom(idx));
                            } else {
                                return None;
                            }
                        }
                    }
                }
                if body_atoms.is_empty() {
                    return None;
                }
                // Reject self-recursive term-growing Horn rules (`r x y => r (s x) (s y)` or
                // `r P => r (λx. P x ∧ P x)`): forward fixpoint chaining would unroll an unbounded
                // chain and flood `work_ctx`, whereas acyclic hierarchies and flat permutations stay finite.
                if body_atoms.iter().any(|(h, _)| h == concl_head)
                    && concl_args.iter().any(|a| {
                        !matches!(
                            a,
                            CanonicalTerm::Bound(_)
                                | CanonicalTerm::Global(_)
                                | CanonicalTerm::Intrinsic(_)
                                | CanonicalTerm::OpaqueInteger(_)
                                | CanonicalTerm::Truth
                                | CanonicalTerm::Falsum
                        )
                    })
                {
                    return None;
                }
                let mut covered = vec![false; k];
                for (_, atom) in &body_atoms {
                    let mut used = vec![false; k];
                    if !triggers::collect_prefix_slots(atom, k, 0, &mut used) {
                        return None;
                    }
                    for (c, u) in covered.iter_mut().zip(used) {
                        *c |= u;
                    }
                }
                if !covered.iter().all(|&c| c) {
                    return None;
                }
                Some(HoHornRule {
                    source,
                    level,
                    steps,
                    k,
                    body_atoms,
                    concl_head: concl_head.clone(),
                })
            };

        let mut scan_credit = 0usize;
        let mut horn_rules: Vec<HoHornRule<G>> = Vec::new();
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate().rev().take(256) {
            if !budget.prepay(1, &mut scan_credit) {
                return;
            }
            if let Some(r) = extract_ho_horn(hyp_ref(&self.work_ctx, ix), 0, h.term()) {
                horn_rules.push(r);
            }
        }
        for (ix, emb) in round.embedded_premises.iter().enumerate() {
            let src = FactRef::Premise(ix);
            if !round.is_connected(src) {
                continue;
            }
            if !budget.prepay(1, &mut scan_credit) {
                return;
            }
            let lvl = fact_sine_level(src, &round.prem_levels);
            if let Some(r) = extract_ho_horn(src, lvl, emb) {
                horn_rules.push(r);
            }
        }
        if horn_rules.is_empty() {
            return;
        }
        horn_rules.sort_by_key(|r| (r.level, r.body_atoms.len(), r.k));

        // Index rigid-headed atomic facts by head global for O(1) Horn body matching.
        let mut facts_by_head: BTreeMap<G, Vec<(FactRef, CanonicalTerm<G>)>> = BTreeMap::new();
        let mut known_facts: BTreeSet<CanonicalTerm<G>> = BTreeSet::new();
        let mut total_facts = 0usize;
        let mut index_atom = |src: FactRef, t: &CanonicalTerm<G>| {
            if total_facts >= 512 {
                return;
            }
            if let CanonicalTerm::App(_, _) = t {
                if let CanonicalTerm::Global(g) = t.application_spine().0 {
                    if known_facts.insert(t.clone()) {
                        let bucket = facts_by_head.entry(g.clone()).or_default();
                        if bucket.len() < 64 {
                            bucket.push((src, t.clone()));
                            total_facts += 1;
                        }
                    }
                }
            }
        };
        for (ix, h) in self.work_ctx.hypotheses().iter().enumerate().rev().take(256) {
            if !budget.prepay(1, &mut scan_credit) {
                return;
            }
            index_atom(hyp_ref(&self.work_ctx, ix), h.term());
        }
        let mut conn_fact_prems: Vec<(u8, usize)> = Vec::new();
        for ix in 0..round.embedded_premises.len() {
            let src = FactRef::Premise(ix);
            if !round.is_connected(src) {
                continue;
            }
            if !budget.prepay(1, &mut scan_credit) {
                return;
            }
            conn_fact_prems.push((fact_sine_level(src, &round.prem_levels), ix));
        }
        conn_fact_prems.sort_unstable();
        for (_, ix) in conn_fact_prems {
            if !budget.prepay(1, &mut scan_credit) {
                return;
            }
            index_atom(FactRef::Premise(ix), &round.embedded_premises[ix]);
        }
        if facts_by_head.is_empty() {
            return;
        }

        #[allow(clippy::too_many_arguments)]
        fn match_horn_atoms<G: Clone + Ord>(
            pos: usize,
            order: &[usize],
            atoms: &[(G, CanonicalTerm<G>)],
            k: usize,
            facts_by_head: &BTreeMap<G, Vec<(FactRef, CanonicalTerm<G>)>>,
            bindings: &mut [Option<CanonicalTerm<G>>],
            matched_refs: &mut [Option<FactRef>],
            out: &mut Vec<(Vec<CanonicalTerm<G>>, Vec<FactRef>)>,
            bt_steps: &mut usize,
            budget: &mut BudgetTracker,
            credit: &mut usize,
        ) -> bool {
            if out.len() >= 4 || *bt_steps >= 64 {
                return true;
            }
            if pos == order.len() {
                if bindings.iter().all(Option::is_some) && matched_refs.iter().all(Option::is_some)
                {
                    out.push((
                        bindings.iter().map(|b| b.clone().unwrap()).collect(),
                        matched_refs.iter().map(|r| r.unwrap()).collect(),
                    ));
                }
                return true;
            }
            let ai = order[pos];
            let (head, pat) = &atoms[ai];
            let Some(cands) = facts_by_head.get(head) else {
                return true;
            };
            for (fref, fterm) in cands {
                if out.len() >= 4 || *bt_steps >= 64 {
                    return true;
                }
                *bt_steps += 1;
                let mut next_b = bindings.to_vec();
                let Some(ok) = triggers::match_metered(
                    pat,
                    fterm,
                    k,
                    0,
                    0,
                    &mut next_b,
                    &mut |n| budget.prepay(n, credit).then_some(()),
                ) else {
                    return false;
                };
                if !ok {
                    continue;
                }
                matched_refs[ai] = Some(*fref);
                if !match_horn_atoms(
                    pos + 1,
                    order,
                    atoms,
                    k,
                    facts_by_head,
                    &mut next_b,
                    matched_refs,
                    out,
                    bt_steps,
                    budget,
                    credit,
                ) {
                    return false;
                }
                matched_refs[ai] = None;
            }
            true
        }

        let max_total = max_ho_instances_total(budget);
        let mut guard_index: Option<GuardIndex<G>> = None;
        let mut seen_firings: BTreeSet<(FactRef, Vec<CanonicalTerm<G>>)> = BTreeSet::new();
        let mut derived_cnt = 0usize;

        for _pass in 0..16usize {
            let mut round_changed = false;
            for rule in &horn_rules {
                if derived_cnt >= 32
                    || self.total_ho_instances >= max_total
                    || reconstructor.rejection().is_some()
                {
                    return;
                }
                if !budget.prepay(1, &mut scan_credit) {
                    return;
                }
                if !rule
                    .body_atoms
                    .iter()
                    .all(|(h, _)| facts_by_head.contains_key(h))
                {
                    continue;
                }
                let mut order: Vec<usize> = (0..rule.body_atoms.len()).collect();
                order.sort_by_key(|&i| {
                    facts_by_head
                        .get(&rule.body_atoms[i].0)
                        .map_or(0, Vec::len)
                });
                let mut bindings = vec![None; rule.k];
                let mut matched_refs = vec![None; rule.body_atoms.len()];
                let mut matches = Vec::new();
                let mut bt_steps = 0usize;
                if !match_horn_atoms(
                    0,
                    &order,
                    &rule.body_atoms,
                    rule.k,
                    &facts_by_head,
                    &mut bindings,
                    &mut matched_refs,
                    &mut matches,
                    &mut bt_steps,
                    budget,
                    &mut scan_credit,
                ) {
                    return;
                }
                for (args, prem_refs) in matches {
                    if derived_cnt >= 32
                        || self.total_ho_instances >= max_total
                        || reconstructor.rejection().is_some()
                    {
                        return;
                    }
                    if !seen_firings.insert((rule.source, args.clone())) {
                        continue;
                    }
                    if !budget.consume_work(2) {
                        return;
                    }
                    let gidx = guard_index.get_or_insert_with(|| {
                        GuardIndex::build(&self.work_ctx, round, budget, &mut scan_credit)
                    });
                    let mut trial_rec = reconstructor.clone();
                    let built = (|| -> Result<Option<BuiltProof<G>>, ReconstructError> {
                        let mut pf = materialize_fact(rule.source, &self.work_ctx, &mut trial_rec)?;
                        let mut arg_i = 0usize;
                        for st in &rule.steps {
                            match st {
                                HoHornStep::Forall(expected_ty) => {
                                    let a_sc = self
                                        .work_ctx
                                        .scoped_term(&args[arg_i])
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    if a_sc.core_type() != expected_ty {
                                        return Ok(None);
                                    }
                                    pf = trial_rec.prove_forall_elim(pf, a_sc)?;
                                    arg_i += 1;
                                }
                                HoHornStep::Guard => {
                                    let CanonicalTerm::Imp(ant, _) = pf.statement().term() else {
                                        return Ok(None);
                                    };
                                    let ant_t = beta_norm(ant, budget);
                                    let ant_pf = if ant_t != **ant {
                                        let Some(p) = prove_guard_formula(
                                            &self.work_ctx,
                                            &ant_t,
                                            0,
                                            gidx,
                                            2,
                                            budget,
                                            &mut scan_credit,
                                            &mut trial_rec,
                                        )?
                                        else {
                                            return Ok(None);
                                        };
                                        let raw_sc = self
                                            .work_ctx
                                            .scoped_term(ant)
                                            .map_err(|_| ReconstructError::CoreCheck)?;
                                        trial_rec.prove_convert_in(&self.work_ctx, p, &raw_sc)?
                                    } else {
                                        let Some(p) = prove_guard_formula(
                                            &self.work_ctx,
                                            ant,
                                            0,
                                            gidx,
                                            2,
                                            budget,
                                            &mut scan_credit,
                                            &mut trial_rec,
                                        )?
                                        else {
                                            return Ok(None);
                                        };
                                        p
                                    };
                                    pf = trial_rec.prove_imp_elim(pf, ant_pf)?;
                                }
                                HoHornStep::PremiseAtom(pi) => {
                                    let CanonicalTerm::Imp(ant, _) = pf.statement().term() else {
                                        return Ok(None);
                                    };
                                    let mut prem_pf = materialize_fact(
                                        prem_refs[*pi],
                                        &self.work_ctx,
                                        &mut trial_rec,
                                    )?;
                                    if prem_pf.statement().term() != ant.as_ref() {
                                        if beta_norm(prem_pf.statement().term(), budget)
                                            != beta_norm(ant, budget)
                                        {
                                            return Ok(None);
                                        }
                                        let raw_sc = self
                                            .work_ctx
                                            .scoped_term(ant)
                                            .map_err(|_| ReconstructError::CoreCheck)?;
                                        prem_pf = trial_rec.prove_convert_in(
                                            &self.work_ctx,
                                            prem_pf,
                                            &raw_sc,
                                        )?;
                                    }
                                    pf = trial_rec.prove_imp_elim(pf, prem_pf)?;
                                }
                            }
                        }
                        let raw_t = pf.statement().term().clone();
                        let norm_t = beta_norm(&raw_t, budget);
                        if norm_t != raw_t {
                            let norm_sc = self
                                .work_ctx
                                .scoped_term(&norm_t)
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            pf = trial_rec.prove_convert_in(&self.work_ctx, pf, &norm_sc)?;
                        }
                        Ok(Some(pf))
                    })();
                    if let Ok(Some(inst_pf)) = built {
                        let stmt_t = inst_pf.statement().term().clone();
                        let stmt_sz = term_size_bounded(&stmt_t, 257);
                        if stmt_sz <= 256
                            && !self.known_hyps.contains(&stmt_t)
                            && self.derived_instances.insert(stmt_t.clone())
                        {
                            let extra_w = stmt_sz / 64;
                            if extra_w > 0 && !budget.consume_work(extra_w) {
                                return;
                            }
                            *reconstructor = trial_rec;
                            if let FactRef::Premise(p_ix) = rule.source {
                                self.instantiated_ho_premises.insert(p_ix);
                            }
                            let stmt = inst_pf.statement().clone();
                            self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                            self.wrappers
                                .push(HoWrapper::CutLemma { stmt, pf: inst_pf });
                            let new_ref = hyp_ref(&self.work_ctx, 0);
                            self.known_hyps.insert(stmt_t.clone());
                            if known_facts.insert(stmt_t.clone()) && total_facts < 512 {
                                let bucket =
                                    facts_by_head.entry(rule.concl_head.clone()).or_default();
                                if bucket.len() < 64 {
                                    bucket.push((new_ref, stmt_t));
                                    total_facts += 1;
                                }
                            }
                            self.total_ho_instances += 1;
                            derived_cnt += 1;
                            self.progress = true;
                            round_changed = true;
                        }
                    }
                }
            }
            if !round_changed {
                break;
            }
        }
    }

    fn instantiate_interleaved_ho(
        &mut self,
        round: &Round<G>,
        axioms: &[InterleavedHoAxiom<G>],
        cands: &Candidates<G>,
        index: &occurrences::Index<'_, G, usize>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        let max_total = max_ho_instances_total(budget);
        let max_per_ax = if budget.is_tier2() { 8 } else { 4 };
        let mut scan_credit = 0usize;
        let mut guard_index: Option<GuardIndex<G>> = None;
        // Collect up to 4 local `Set` parameters (goal-occurring ambient `Bound`s first, then
        // other `Set` `Bound`s and goal-occurring `Set` constants) for instantiating parametric
        // `hit.depth == 1` premise triggers (e.g. `∀a:$i. g(a) => Closed(GSPEC(λx. (x, x >= a)))`).
        let mut local_set_params: Vec<CanonicalTerm<G>> = Vec::new();
        {
            let mut other_bounds: Vec<CanonicalTerm<G>> = Vec::new();
            for (bi, ty) in crate::engines::patterns::outer_bindings(self.work_ctx.types()) {
                if *ty == CoreType::Set {
                    let b = CanonicalTerm::Bound(bi);
                    if contains_term(self.work_goal.term(), &b, 0) {
                        local_set_params.push(b);
                    } else {
                        other_bounds.push(b);
                    }
                }
            }
            for b in other_bounds {
                if local_set_params.len() >= 4 {
                    break;
                }
                local_set_params.push(b);
            }
            if local_set_params.len() < 4 {
                if let Some(sets) = cands.by_ty.get(&CoreType::Set) {
                    for t in sets {
                        if local_set_params.len() >= 4 {
                            break;
                        }
                        if matches!(t, CanonicalTerm::Global(_))
                            && contains_term(self.work_goal.term(), t, 0)
                            && !local_set_params.contains(t)
                        {
                            local_set_params.push(t.clone());
                        }
                    }
                }
            }
            local_set_params.truncate(4);
        }
        for ax in axioms {
            if self.total_ho_instances >= max_total
                || reconstructor.rejection().is_some()
            {
                break;
            }
            let k = ax.prefix_types.len();
            let inner_cnt = k.saturating_sub(ax.outer_sets);
            if inner_cnt == 0 {
                continue;
            }
            let max_cum_per_ax = if inner_cnt >= 3 {
                if budget.is_tier2() { 10 } else { 6 }
            } else if budget.is_tier2() {
                16
            } else {
                8
            };
            if self
                .tried_interleaved
                .get(&ax.source)
                .is_some_and(|t| t.len() >= max_cum_per_ax)
            {
                continue;
            }
            // Collect BOTH complete AND partial closed trigger matches over slots `ax.outer_sets..k`,
            // strictly prioritizing local hits (`work_goal` + local hyps) ahead of premise hits so
            // multi-HO-arg guarded axioms (e.g., `∀f. guard(f) => ∀g. guard(g) => ...` in Isabelle /
            // HOL4 / CoqHammer) can join complementary partial triggers (`sum @ f` + `sum @ g`)!
            let max_partials: usize = if budget.is_tier2() { 36 } else { 24 };
            let n_trigs = ax.triggers.len().max(1);
            let per_trig_cap = (max_partials / n_trigs).max(8);
            let mut matched_tuples: Vec<Vec<CanonicalTerm<G>>> = Vec::new();
            let mut full_closed_tuples: Vec<Vec<CanonicalTerm<G>>> = Vec::new();
            let max_full_closed = max_per_ax.min(8);
            let mut seen_tuples: BTreeSet<Vec<CanonicalTerm<G>>> = self
                .tried_interleaved
                .get(&ax.source)
                .cloned()
                .unwrap_or_default();
            // Collect partials PER TRIGGER (prioritizing goal hits -> smallest local hits ->
            // premise hits), then interleave across triggers by rank so Chebyshev-shell joining
            // pairs all slot-0 values fairly with all slot-1 values without one trigger starving others!
            // Sort triggers descending by `(covers_full_0_to_k, covers_inner, num_covered_slots)` so
            // all-slot triggers (e.g. `SUM_IMAGE f (INSERT e s)`) always run before narrow guard
            // triggers (`FINITE s`) when `ax.outer_sets > 0`.
            if !budget.prepay(ax.triggers.len(), &mut scan_credit) {
                return;
            }
            let mut trig_order: Vec<(usize, bool, bool, usize)> = ax
                .triggers
                .iter()
                .enumerate()
                .map(|(ti, trig)| {
                    let mut used = vec![false; k];
                    let ok = triggers::collect_prefix_slots(trig, k, 0, &mut used);
                    let covers_full = ok && ax.outer_sets > 0 && used.iter().all(|&u| u);
                    let covers_inner =
                        inner_cnt == 1 || (ok && (ax.outer_sets..k).all(|s| used[s]));
                    let n_slots = if ok {
                        used.iter().filter(|&&u| u).count()
                    } else {
                        0
                    };
                    (ti, covers_full, covers_inner, n_slots)
                })
                .collect();
            trig_order.sort_by(|a, b| {
                b.1.cmp(&a.1)
                    .then_with(|| b.2.cmp(&a.2))
                    .then_with(|| b.3.cmp(&a.3))
                    .then_with(|| a.0.cmp(&b.0))
            });
            let mut by_trig_partials: Vec<Vec<(bool, Vec<Option<CanonicalTerm<G>>>)>> =
                Vec::with_capacity(n_trigs);
            for &(ti, covers_full, trig_covers_all, _) in &trig_order {
                let trig = &ax.triggers[ti];
                let full_done = !covers_full || full_closed_tuples.len() >= max_full_closed;
                if matched_tuples.len() >= max_per_ax && full_done {
                    break;
                }
                if inner_cnt > 6 && !trig_covers_all && !covers_full {
                    continue;
                }
                let hits = index.hits(trig, k, 0);
                let mut trig_local: Vec<(bool, usize, Vec<Option<CanonicalTerm<G>>>)> = Vec::new();
                let mut trig_prem: Vec<(usize, Vec<Option<CanonicalTerm<G>>>)> = Vec::new();
                let mut seen_trig: BTreeSet<Vec<Option<CanonicalTerm<G>>>> = BTreeSet::new();
                for want_local in [true, false] {
                    let full_done = !covers_full || full_closed_tuples.len() >= max_full_closed;
                    if (matched_tuples.len() >= max_per_ax && full_done)
                        || (!trig_covers_all
                            && !covers_full
                            && (trig_local.len() + trig_prem.len()) >= per_trig_cap * 2)
                    {
                        break;
                    }
                    for hit in hits {
                        let is_local = hit.source < cands.local_formula_count;
                        if is_local != want_local {
                            continue;
                        }
                        let full_done = !covers_full || full_closed_tuples.len() >= max_full_closed;
                        if (matched_tuples.len() >= max_per_ax && full_done)
                            || (!trig_covers_all
                                && !covers_full
                                && (trig_local.len() + trig_prem.len()) >= per_trig_cap * 2)
                        {
                            break;
                        }
                        let mut bindings = vec![None; k];
                        let Some(ok) = triggers::match_metered(
                            trig,
                            hit.term,
                            k,
                            hit.depth,
                            0,
                            &mut bindings,
                            &mut |n| budget.prepay(n, &mut scan_credit).then_some(()),
                        ) else {
                            return;
                        };
                        if !ok {
                            continue;
                        }
                        // When `ax.outer_sets > 0` and this trigger hit closed-binds ALL `0..k`
                        // slots (including leading `Set` binders, e.g. `SUM_IMAGE f (INSERT e EMPTY)`),
                        // collect the closed ground instance directly so `discharge_leading_guards`
                        // sheds `g_s1(e)` / `FINITE(EMPTY)` and exposes ground terms like
                        // `DELETE EMPTY e` to downstream `cong_*` rules!
                        if ax.outer_sets > 0 && full_closed_tuples.len() < max_full_closed {
                            let mut full_args = Vec::with_capacity(k);
                            let mut all_closed = true;
                            for val_opt in &bindings {
                                if let Some(val) = val_opt {
                                    if let Some(closed) = unshift_canonical(val, hit.depth, 0) {
                                        full_args.push(closed);
                                        continue;
                                    }
                                }
                                all_closed = false;
                                break;
                            }
                            if all_closed {
                                let norm_key: Vec<CanonicalTerm<G>> = full_args
                                    .iter()
                                    .map(|t| beta_norm(t, budget))
                                    .collect();
                                if seen_tuples.insert(norm_key) {
                                    full_closed_tuples.push(full_args);
                                }
                            }
                        }
                        let mut candidate_partials: Vec<(Vec<Option<CanonicalTerm<G>>>, usize)> =
                            Vec::new();
                        {
                            let mut partial: Vec<Option<CanonicalTerm<G>>> =
                                Vec::with_capacity(inner_cnt);
                            let mut bound_cnt = 0usize;
                            let mut bad_open = false;
                            for slot in ax.outer_sets..k {
                                match &bindings[slot] {
                                    Some(val) => {
                                        if let Some(closed) = unshift_canonical(val, hit.depth, 0) {
                                            partial.push(Some(closed));
                                            bound_cnt += 1;
                                        } else {
                                            bad_open = true;
                                            break;
                                        }
                                    }
                                    None => partial.push(None),
                                }
                            }
                            if !bad_open && bound_cnt > 0 {
                                candidate_partials.push((partial, bound_cnt));
                            } else if bad_open && hit.depth == 1 && !local_set_params.is_empty() {
                                // Parametric `hit.depth == 1` trigger hit (e.g. `∀a:$i. ...`):
                                // instantiate the single enclosing `Bound(0)` with goal-relevant
                                // local `Set` parameters and validate exact slot types via kernel.
                                for param in &local_set_params {
                                    if !budget.prepay(1, &mut scan_credit) {
                                        return;
                                    }
                                    let mut inst_partial: Vec<Option<CanonicalTerm<G>>> =
                                        Vec::with_capacity(inner_cnt);
                                    let mut inst_cnt = 0usize;
                                    let mut ok_param = true;
                                    for slot in ax.outer_sets..k {
                                        match &bindings[slot] {
                                            Some(val) => {
                                                let closed_opt = unshift_canonical(val, 1, 0)
                                                    .or_else(|| {
                                                        let inst = felix_core::instantiate_canonical(
                                                            param, val,
                                                        );
                                                        self.work_ctx
                                                            .scoped_term(&inst)
                                                            .ok()
                                                            .filter(|sc| {
                                                                sc.core_type()
                                                                    == &ax.prefix_types[slot]
                                                            })
                                                            .map(|_| inst)
                                                    });
                                                if let Some(closed) = closed_opt {
                                                    inst_partial.push(Some(closed));
                                                    inst_cnt += 1;
                                                } else {
                                                    ok_param = false;
                                                    break;
                                                }
                                            }
                                            None => inst_partial.push(None),
                                        }
                                    }
                                    if ok_param && inst_cnt > 0 {
                                        candidate_partials.push((inst_partial, inst_cnt));
                                    }
                                }
                            }
                        }
                        for (partial, bound_cnt) in candidate_partials {
                            if bound_cnt == inner_cnt {
                                let closed_args: Vec<CanonicalTerm<G>> =
                                    partial.into_iter().map(Option::unwrap).collect();
                                let norm_key: Vec<CanonicalTerm<G>> = closed_args
                                    .iter()
                                    .map(|t| beta_norm(t, budget))
                                    .collect();
                                if matched_tuples.len() < max_per_ax && seen_tuples.insert(norm_key)
                                {
                                    matched_tuples.push(closed_args);
                                }
                            } else if inner_cnt <= 6
                                && (trig_local.len() + trig_prem.len()) < per_trig_cap * 2
                            {
                                let norm_part: Vec<Option<CanonicalTerm<G>>> = partial
                                    .into_iter()
                                    .map(|o| o.map(|t| beta_norm(&t, budget)))
                                    .collect();
                                if seen_trig.insert(norm_part.clone()) {
                                    let sz: usize = norm_part
                                        .iter()
                                        .flatten()
                                        .map(|t| term_size_bounded(t, 64))
                                        .sum();
                                    if is_local {
                                        trig_local.push((hit.source != 0, sz, norm_part));
                                    } else {
                                        trig_prem.push((sz, norm_part));
                                    }
                                }
                            }
                        }
                    }
                }
                // Goal hits (`hit.source == 0`) first, then compact local lambdas before bloated nested ones.
                trig_local.sort_by_key(|(not_goal, sz, _)| (*not_goal, *sz));
                trig_prem.sort_by_key(|(sz, _)| *sz);
                let mut merged_trig: Vec<(bool, Vec<Option<CanonicalTerm<G>>>)> =
                    Vec::with_capacity(per_trig_cap);
                for (not_goal, _, p) in trig_local {
                    if merged_trig.len() >= per_trig_cap {
                        break;
                    }
                    merged_trig.push((!not_goal, p));
                }
                for (_, p) in trig_prem {
                    if merged_trig.len() >= per_trig_cap {
                        break;
                    }
                    merged_trig.push((false, p));
                }
                by_trig_partials.push(merged_trig);
            }

            // Interleave partials across triggers by rank (`rank = 0, 1, 2, ...`) into `partials`.
            let mut partials: Vec<(bool, Vec<Option<CanonicalTerm<G>>>)> =
                Vec::with_capacity(max_partials);
            let mut seen_partials: BTreeSet<Vec<Option<CanonicalTerm<G>>>> = BTreeSet::new();
            let max_rank = by_trig_partials.iter().map(Vec::len).max().unwrap_or(0);
            'interleave: for rank in 0..max_rank {
                for bucket in &by_trig_partials {
                    if partials.len() >= max_partials {
                        break 'interleave;
                    }
                    if let Some((is_g, p)) = bucket.get(rank) {
                        if seen_partials.insert(p.clone()) {
                            partials.push((*is_g, p.clone()));
                        }
                    }
                }
            }
            if inner_cnt <= 6 && matched_tuples.len() < max_per_ax && partials.len() >= 2 {
                let try_merge = |a: &[Option<CanonicalTerm<G>>],
                                 b: &[Option<CanonicalTerm<G>>]|
                 -> Option<(Vec<Option<CanonicalTerm<G>>>, usize)> {
                    let mut merged = Vec::with_capacity(inner_cnt);
                    let mut fills_new = false;
                    let mut a_only = false;
                    let mut missing = 0usize;
                    for s in 0..inner_cnt {
                        match (&a[s], &b[s]) {
                            (Some(v1), Some(v2)) => {
                                if v1 != v2 {
                                    return None;
                                }
                                merged.push(Some(v1.clone()));
                            }
                            (Some(v1), None) => {
                                a_only = true;
                                merged.push(Some(v1.clone()));
                            }
                            (None, Some(v2)) => {
                                fills_new = true;
                                merged.push(Some(v2.clone()));
                            }
                            (None, None) => {
                                missing += 1;
                                merged.push(None);
                            }
                        }
                    }
                    (fills_new && a_only).then_some((merged, missing))
                };
                let any_goal = partials.iter().any(|(g, _)| *g);
                let mut frontier: Vec<Vec<Option<CanonicalTerm<G>>>> = Vec::new();
                let mut seen_states: BTreeSet<Vec<Option<CanonicalTerm<G>>>> = BTreeSet::new();
                let mut diag_deferred: Vec<Vec<CanonicalTerm<G>>> = Vec::new();
                for want_goal_pair in [true, false] {
                    if want_goal_pair && !any_goal {
                        continue;
                    }
                    for shell in 1..partials.len() {
                        if matched_tuples.len() >= max_per_ax {
                            break;
                        }
                        for i in 0..shell {
                            if matched_tuples.len() >= max_per_ax {
                                break;
                            }
                            let is_goal_pair = partials[i].0 || partials[shell].0;
                            if is_goal_pair != want_goal_pair {
                                continue;
                            }
                            if !budget.prepay(1, &mut scan_credit) {
                                return;
                            }
                            let Some((merged, missing)) =
                                try_merge(&partials[i].1, &partials[shell].1)
                            else {
                                continue;
                            };
                            if missing == 0 {
                                let args: Vec<CanonicalTerm<G>> =
                                    merged.into_iter().map(Option::unwrap).collect();
                                let is_diag = args.len() == 2 && args[0] == args[1];
                                if is_diag {
                                    if diag_deferred.len() < max_per_ax {
                                        diag_deferred.push(args);
                                    }
                                } else if seen_tuples.insert(args.clone()) {
                                    matched_tuples.push(args);
                                }
                            } else if frontier.len() < 16 && seen_states.insert(merged.clone()) {
                                frontier.push(merged);
                            }
                        }
                    }
                }
                for args in diag_deferred {
                    if matched_tuples.len() >= max_per_ax {
                        break;
                    }
                    if seen_tuples.insert(args.clone()) {
                        matched_tuples.push(args);
                    }
                }
                // One bounded 3-way extension pass for 3+ inner-slot interleaved axioms.
                if inner_cnt >= 3 && matched_tuples.len() < max_per_ax && !frontier.is_empty() {
                    for st in &frontier {
                        if matched_tuples.len() >= max_per_ax {
                            break;
                        }
                        for (_, p) in &partials {
                            if matched_tuples.len() >= max_per_ax {
                                break;
                            }
                            if !budget.prepay(1, &mut scan_credit) {
                                return;
                            }
                            if let Some((merged, 0)) = try_merge(st, p) {
                                let args: Vec<CanonicalTerm<G>> =
                                    merged.into_iter().map(Option::unwrap).collect();
                                if seen_tuples.insert(args.clone()) {
                                    matched_tuples.push(args);
                                }
                            }
                        }
                    }
                }
            }
            // Bounded single-missing-slot fill (up to 4 total) when joins still left slots open.
            let fill_cap = max_per_ax.min(4);
            if inner_cnt <= 6 && matched_tuples.len() < fill_cap {
                for (_, p) in partials {
                    if matched_tuples.len() >= fill_cap {
                        break;
                    }
                    let missing: Vec<usize> = p
                        .iter()
                        .enumerate()
                        .filter_map(|(i, o)| o.is_none().then_some(i))
                        .collect();
                    if missing.len() != 1 {
                        continue;
                    }
                    let ms = missing[0];
                    let Some(ty_cands) = cands.by_ty.get(&ax.prefix_types[ax.outer_sets + ms])
                    else {
                        continue;
                    };
                    for c in ty_cands.iter().take(4) {
                        if matched_tuples.len() >= fill_cap {
                            break;
                        }
                        let cn = beta_norm(c, budget);
                        let filled: Vec<CanonicalTerm<G>> = p
                            .iter()
                            .enumerate()
                            .map(|(i, o)| {
                                if i == ms {
                                    cn.clone()
                                } else {
                                    o.clone().unwrap()
                                }
                            })
                            .collect();
                        if seen_tuples.insert(filled.clone()) {
                            matched_tuples.push(filled);
                        }
                    }
                }
            }
            // Bounded type-directed fallback for SInE-level-0 interleaved HO axioms whose
            // triggers did not match (e.g. bundled conjunctive definitions `∀f. G(f) => ∀P. (D1 & ... & Dk)`
            // where the goal symbol lives in a closed conjunct `Dj` that omits `f, P`).
            if matched_tuples.is_empty()
                && ax.outer_sets == 0
                && inner_cnt <= 2
                && fact_sine_level(ax.source, &round.prem_levels) == 0
            {
                let mut combos: Vec<Vec<CanonicalTerm<G>>> = vec![Vec::new()];
                for ty in &ax.prefix_types {
                    let Some(ty_cands) = cands.by_ty.get(ty) else {
                        combos.clear();
                        break;
                    };
                    let mut next = Vec::new();
                    for prefix in &combos {
                        for c in ty_cands.iter().take(2) {
                            let mut v = prefix.clone();
                            v.push(beta_norm(c, budget));
                            next.push(v);
                            if next.len() >= 4 {
                                break;
                            }
                        }
                        if next.len() >= 4 {
                            break;
                        }
                    }
                    combos = next;
                }
                for args in combos {
                    if seen_tuples.insert(args.clone()) {
                        matched_tuples.push(args);
                    }
                }
            }

            for closed_args in full_closed_tuples.into_iter().chain(matched_tuples.into_iter()) {
                if self.total_ho_instances >= max_total || reconstructor.rejection().is_some() {
                    break;
                }
                if !budget.consume_work(2) {
                    return;
                }
                let is_full_closed = ax.outer_sets > 0 && closed_args.len() == k;
                let norm_key: Vec<CanonicalTerm<G>> =
                    closed_args.iter().map(|t| beta_norm(t, budget)).collect();
                self.tried_interleaved
                    .entry(ax.source)
                    .or_default()
                    .insert(norm_key);
                let eff_outer_sets = if is_full_closed { 0 } else { ax.outer_sets };
                let mut trial_rec = reconstructor.clone();
                let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                    let mut set_ctxs = Vec::with_capacity(eff_outer_sets + 1);
                    set_ctxs.push(self.work_ctx.clone());
                    for _ in 0..eff_outer_sets {
                        let next = set_ctxs.last().unwrap().extend_binder(CoreType::Set);
                        set_ctxs.push(next);
                    }
                    let mut cur_ctx = set_ctxs[eff_outer_sets].clone();
                    let mut pf = materialize_fact(ax.source, &cur_ctx, &mut trial_rec)?;
                    let mut slot_idx = 0usize;
                    let mut opened_ants: Vec<ScopedCheckedCore<G>> = Vec::new();
                    for step in &ax.steps {
                        match step {
                            InterleavedStep::Forall(expected_ty) => {
                                let arg_term = if slot_idx < eff_outer_sets {
                                    CanonicalTerm::Bound(eff_outer_sets - 1 - slot_idx)
                                } else {
                                    let closed = &closed_args[slot_idx - eff_outer_sets];
                                    if eff_outer_sets > 0 {
                                        felix_core::shift_canonical(eff_outer_sets, 0, closed)
                                    } else {
                                        closed.clone()
                                    }
                                };
                                let a_sc = cur_ctx
                                    .scoped_term(&arg_term)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                if a_sc.core_type() != expected_ty {
                                    return Err(ReconstructError::CoreCheck);
                                }
                                pf = trial_rec.prove_forall_elim(pf, a_sc)?;
                                slot_idx += 1;
                            }
                            InterleavedStep::Imp => {
                                let CanonicalTerm::Imp(ant, _) = pf.statement().term() else {
                                    return Err(ReconstructError::CoreCheck);
                                };
                                let ant_sc = cur_ctx
                                    .scoped_term(ant)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                cur_ctx = cur_ctx.extend_hypothesis(ant_sc.clone());
                                pf = pf.weaken_hypotheses(1);
                                let h0 = trial_rec.use_hypothesis_in(&cur_ctx, 0)?;
                                pf = trial_rec.prove_imp_elim(pf, h0)?;
                                opened_ants.push(ant_sc);
                            }
                        }
                    }
                    for ant_sc in opened_ants.into_iter().rev() {
                        pf = trial_rec.prove_imp_intro(ant_sc, pf)?;
                    }
                    for outer_ctx in set_ctxs[..eff_outer_sets].iter().rev() {
                        pf = trial_rec.prove_forall_intro_in(outer_ctx, CoreType::Set, pf)?;
                    }
                    let raw_t = pf.statement().term().clone();
                    let norm_t = beta_norm(&raw_t, budget);
                    if norm_t != raw_t {
                        let norm_sc = self
                            .work_ctx
                            .scoped_term(&norm_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        pf = trial_rec.prove_convert_in(&self.work_ctx, pf, &norm_sc)?;
                    }
                    // Eagerly discharge leading `Imp(ant, rest)` antecedents (including vacuous/
                    // guarded `∀x:Set.`, quantified sort-closure guards `∀x:Set. g(x) => g'(op x)`,
                    // and proved conjuncts of `(A & B) => C`) so deep interleaved axioms shed
                    // proved guards cleanly!
                    if matches!(
                        pf.statement().term(),
                        CanonicalTerm::Imp(_, _) | CanonicalTerm::Forall(CoreType::Set, _)
                    ) {
                        let gidx = guard_index.get_or_insert_with(|| {
                            GuardIndex::build(&self.work_ctx, round, budget, &mut scan_credit)
                        });
                        pf = discharge_leading_guards(
                            &self.work_ctx,
                            pf,
                            gidx,
                            budget,
                            &mut scan_credit,
                            &mut trial_rec,
                        )?;
                    }
                    Ok(pf)
                })();
                if let Ok(inst_pf) = res {
                    let extra_w = term_size_bounded(inst_pf.statement().term(), 512) / 64;
                    if extra_w > 0 && !budget.consume_work(extra_w) {
                        return;
                    }
                    let stmt_t = inst_pf.statement().term().clone();
                    if !self.known_hyps.contains(&stmt_t)
                        && self.derived_instances.insert(stmt_t.clone())
                    {
                        *reconstructor = trial_rec;
                        let stmt = inst_pf.statement().clone();
                        self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                        self.wrappers
                            .push(HoWrapper::CutLemma { stmt, pf: inst_pf });
                        self.known_hyps.insert(stmt_t);
                        if let FactRef::Premise(p_ix) = ax.source {
                            self.instantiated_ho_premises.insert(p_ix);
                        }
                        self.total_ho_instances += 1;
                        self.progress = true;
                    }
                }
            }
        }
    }

    /// Fast check whether any local hypothesis is a guarded FO-argument biconditional
    /// `∀x_1:Set. G_1 => ... => (LHS <=> RHS)` whose RHS exposes HO structure, so
    /// `generate_instances` builds `trigger_index` and invokes `instantiate_guarded` even
    /// when no other HO rule kind is present.
    pub(super) fn has_guarded_fo_biconds(&self, budget: &mut BudgetTracker) -> bool {
        let mut credit = 0usize;
        for h in self.work_ctx.hypotheses().iter().take(64) {
            if !budget.prepay(1, &mut credit) {
                return false;
            }
            let mut m = 0usize;
            let mut n_guards = 0usize;
            let mut cur = h.term();
            for _ in 0..10 {
                match cur {
                    CanonicalTerm::Forall(CoreType::Set, b) if m < 4 => {
                        m += 1;
                        cur = b.as_ref();
                    }
                    CanonicalTerm::Imp(_, b) => {
                        n_guards += 1;
                        cur = b.as_ref();
                    }
                    _ => break,
                }
            }
            if m == 0 || n_guards == 0 {
                continue;
            }
            let CanonicalTerm::Eq(CoreType::Prop, l, r) = cur else {
                continue;
            };
            let set_tys = vec![CoreType::Set; m];
            let mut used = vec![false; m];
            if matches!(l.as_ref(), CanonicalTerm::App(_, _))
                && matches!(
                    l.application_spine().0,
                    CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                )
                && triggers::collect_prefix_slots(l, m, 0, &mut used)
                && used.iter().all(|&u| u)
                && definitions::rhs_has_ho_structure(&self.work_ctx, &set_tys, r, budget, &mut credit)
            {
                return true;
            }
        }
        false
    }

    /// Ground-instantiation of guarded FO-argument biconditional definitions in local hypotheses
    /// (`∀x_1:Set. G_1 => ... => (LHS <=> RHS)` where `RHS` exposes HO structure): matches `LHS`
    /// against local occurrences via `index`, proves each guard via depth-2 ground guard chaining
    /// (against both local hypotheses and ground SInE-connected premises) before installing
    /// `LHS[t̄] <=> RHS[t̄]` (and directly deriving `RHS[t̄]` when `LHS[t̄]` is already a local hyp).
    fn instantiate_guarded_fo_biconds(
        &mut self,
        round: &Round<G>,
        cands: &Candidates<G>,
        index: &occurrences::Index<'_, G, usize>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        let max_total = max_ho_instances_total(budget);
        let mut scan_credit = 0usize;
        let mut emitted = 0usize;

        // Collect candidate guarded FO biconditional hypotheses from `work_ctx`.
        let mut biconds: Vec<(FactRef, Vec<InterleavedStep>, usize, CanonicalTerm<G>)> = Vec::new();
        for (ix, h) in self.work_ctx.hypotheses().iter().take(64).enumerate() {
            let mut steps = Vec::new();
            let mut m = 0usize;
            let mut n_guards = 0usize;
            let mut cur = h.term();
            while steps.len() < 10 {
                match cur {
                    CanonicalTerm::Forall(CoreType::Set, b) if m < 4 => {
                        steps.push(InterleavedStep::Forall(CoreType::Set));
                        m += 1;
                        cur = b.as_ref();
                    }
                    CanonicalTerm::Imp(_, b) => {
                        steps.push(InterleavedStep::Imp);
                        n_guards += 1;
                        cur = b.as_ref();
                    }
                    _ => break,
                }
            }
            if m == 0 || n_guards == 0 {
                continue;
            }
            let CanonicalTerm::Eq(CoreType::Prop, l, r) = cur else {
                continue;
            };
            let set_tys = vec![CoreType::Set; m];
            let mut used = vec![false; m];
            if matches!(l.as_ref(), CanonicalTerm::App(_, _))
                && matches!(
                    l.application_spine().0,
                    CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_)
                )
                && triggers::collect_prefix_slots(l, m, 0, &mut used)
                && used.iter().all(|&u| u)
                && definitions::rhs_has_ho_structure(
                    &self.work_ctx,
                    &set_tys,
                    r,
                    budget,
                    &mut scan_credit,
                )
            {
                biconds.push((hyp_ref(&self.work_ctx, ix), steps, m, l.as_ref().clone()));
            }
        }
        if biconds.is_empty() {
            return;
        }

        let mut guard_index: Option<GuardIndex<G>> = None;
        for (src, steps, m, lhs_pat) in biconds {
            if emitted >= 12
                || self.total_ho_instances >= max_total
                || reconstructor.rejection().is_some()
            {
                break;
            }
            let hits = index.hits(&lhs_pat, m, 0);
            let mut matched: Vec<Vec<CanonicalTerm<G>>> = Vec::new();
            let mut seen_args: BTreeSet<Vec<CanonicalTerm<G>>> = BTreeSet::new();
            for hit in hits {
                if hit.source >= cands.local_formula_count || matched.len() >= 8 {
                    continue;
                }
                let mut bindings = vec![None; m];
                let Some(ok) = triggers::match_metered(
                    &lhs_pat,
                    hit.term,
                    m,
                    hit.depth,
                    0,
                    &mut bindings,
                    &mut |n| budget.prepay(n, &mut scan_credit).then_some(()),
                ) else {
                    return;
                };
                if !ok || bindings.iter().any(Option::is_none) {
                    continue;
                }
                let mut closed = Vec::with_capacity(m);
                let mut all_closed = true;
                for v in bindings.into_iter().flatten() {
                    if let Some(c) = unshift_canonical(&v, hit.depth, 0) {
                        closed.push(beta_norm(&c, budget));
                    } else {
                        all_closed = false;
                        break;
                    }
                }
                if all_closed && seen_args.insert(closed.clone()) {
                    matched.push(closed);
                }
            }
            if matched.is_empty() {
                continue;
            }
            let gidx = guard_index.get_or_insert_with(|| {
                GuardIndex::build(&self.work_ctx, round, budget, &mut scan_credit)
            });
            for args in matched {
                if emitted >= 12
                    || self.total_ho_instances >= max_total
                    || reconstructor.rejection().is_some()
                {
                    break;
                }
                if !budget.consume_work(2) {
                    return;
                }
                let mut trial_rec = reconstructor.clone();
                let built = (|| -> Result<Option<(BuiltProof<G>, Option<BuiltProof<G>>)>, ReconstructError> {
                    let mut pf = materialize_fact(src, &self.work_ctx, &mut trial_rec)?;
                    let mut arg_i = 0usize;
                    for st in &steps {
                        match st {
                            InterleavedStep::Forall(_) => {
                                let a_sc = self
                                    .work_ctx
                                    .scoped_term(&args[arg_i])
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                if *a_sc.core_type() != CoreType::Set {
                                    return Ok(None);
                                }
                                pf = trial_rec.prove_forall_elim(pf, a_sc)?;
                                arg_i += 1;
                            }
                            InterleavedStep::Imp => {
                                let CanonicalTerm::Imp(ant, _) = pf.statement().term() else {
                                    return Ok(None);
                                };
                                let ant_t = beta_norm(ant, budget);
                                let ant_pf = if ant_t != **ant {
                                    let Some(p) = prove_guard_formula(
                                        &self.work_ctx,
                                        &ant_t,
                                        0,
                                        gidx,
                                        2,
                                        budget,
                                        &mut scan_credit,
                                        &mut trial_rec,
                                    )? else {
                                        return Ok(None);
                                    };
                                    let raw_sc = self
                                        .work_ctx
                                        .scoped_term(ant)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    trial_rec.prove_convert_in(&self.work_ctx, p, &raw_sc)?
                                } else {
                                    let Some(p) = prove_guard_formula(
                                        &self.work_ctx,
                                        ant,
                                        0,
                                        gidx,
                                        2,
                                        budget,
                                        &mut scan_credit,
                                        &mut trial_rec,
                                    )? else {
                                        return Ok(None);
                                    };
                                    p
                                };
                                pf = trial_rec.prove_imp_elim(pf, ant_pf)?;
                            }
                        }
                    }
                    let raw_t = pf.statement().term().clone();
                    let norm_t = beta_norm(&raw_t, budget);
                    if norm_t != raw_t {
                        let norm_sc = self
                            .work_ctx
                            .scoped_term(&norm_t)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        pf = trial_rec.prove_convert_in(&self.work_ctx, pf, &norm_sc)?;
                    }
                    // If `LHS` of `LHS <=> RHS` is already a local hypothesis, immediately also
                    // derive `RHS` via `prove_eq_mp` so downstream HO triggers see `RHS` directly!
                    let rhs_pf = if let CanonicalTerm::Eq(CoreType::Prop, l, _) = pf.statement().term()
                    {
                        if let Some(lh_ix) = self
                            .work_ctx
                            .hypotheses()
                            .iter()
                            .position(|h| h.term() == l.as_ref())
                        {
                            let lh_pf = trial_rec.use_hypothesis_in(&self.work_ctx, lh_ix)?;
                            Some(trial_rec.prove_eq_mp(pf.clone(), lh_pf)?)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    Ok(Some((pf, rhs_pf)))
                })();
                if let Ok(Some((bicond_pf, rhs_opt))) = built {
                    let b_t = bicond_pf.statement().term().clone();
                    let need_b = !self.known_hyps.contains(&b_t);
                    let need_r = rhs_opt
                        .as_ref()
                        .is_some_and(|rp| !self.known_hyps.contains(rp.statement().term()));
                    if !need_b && !need_r {
                        continue;
                    }
                    if need_b {
                        let extra_w = term_size_bounded(&b_t, 512) / 64;
                        if extra_w > 0 && !budget.consume_work(extra_w) {
                            return;
                        }
                    }
                    *reconstructor = trial_rec;
                    let mut pushed_b = false;
                    if need_b && self.known_hyps.insert(b_t) {
                        let stmt = bicond_pf.statement().clone();
                        self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                        self.wrappers
                            .push(HoWrapper::CutLemma { stmt, pf: bicond_pf });
                        self.total_ho_instances += 1;
                        emitted += 1;
                        self.progress = true;
                        pushed_b = true;
                    }
                    if let Some(mut rp) = rhs_opt {
                        let r_t = rp.statement().term().clone();
                        if !self.known_hyps.contains(&r_t) {
                            let extra_w = term_size_bounded(&r_t, 512) / 64;
                            if extra_w > 0 && !budget.consume_work(extra_w) {
                                return;
                            }
                            if self.known_hyps.insert(r_t) {
                                if pushed_b {
                                    rp = rp.weaken_hypotheses(1);
                                }
                                let stmt = rp.statement().clone();
                                self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                                self.wrappers.push(HoWrapper::CutLemma { stmt, pf: rp });
                                self.total_ho_instances += 1;
                                emitted += 1;
                                self.progress = true;
                            }
                        }
                    }
                }
            }
        }
    }
}
