use super::*;
use std::collections::HashSet;
use std::ptr::from_ref;

const MAX_MULTI_EXISTS: usize = 12;
const MAX_CONJ_ATOMS: usize = 64;
const MAX_HYP_ATOMS: usize = 512;
const MAX_WITNESS_CANDS: usize = 4;
const MAX_WITNESS_TUPLES: usize = 3;

/// Probe one rigid tuple in the unmodified local context. A projection
/// from a hypothesis is cheaper than splitting every disjunction it
/// contains. Keep the usual decomposition pass for missing witnesses.
pub(super) fn project_tuple<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = problem.ctx;
    let (types, inner) = peel_exists_prefix(problem.goal.term());
    // Short tuples and quantified residue fit the normal splitter.
    // Use this probe for larger tuples with a ground conjunction.
    if types.len() < 3 || !matches!(inner, CanonicalTerm::And(..)) {
        return None;
    }
    let mut atoms = Vec::new();
    flatten_conj_atoms(inner, &mut atoms);
    if atoms.iter().any(|t| {
        matches!(
            t,
            CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..) | CanonicalTerm::Imp(..)
        )
    }) {
        return None;
    }
    budget
        .consume_work(64 + ctx.hypotheses().len() * types.len())
        .then_some(())?;
    let mut tuples = find_multi_exists_witnesses(ctx, &types, inner, 1, 64);
    let witnesses = tuples.pop()?;
    let mut cur = problem.goal.term().clone();
    let mut frames = Vec::new();
    for arg in witnesses {
        let CanonicalTerm::Exists(ty, b) = &cur else {
            return None;
        };
        let w = ctx.scoped_term(&arg).ok()?;
        if w.core_type() != ty {
            return None;
        }
        let body = ctx.extend_binder(ty.clone()).scoped_term(b).ok()?;
        frames.push((w, body));
        cur = felix_core::instantiate_canonical(&arg, b);
    }
    let mut proof = locality::justify(ctx, &cur, budget, rec, MAX_CONJ_ATOMS)?;
    for (w, body) in frames.into_iter().rev() {
        proof = rec.prove_exists_intro_in(ctx, w, body, proof).ok()?;
    }
    Some(proof)
}

fn peel_exists_prefix<'a, G>(
    mut term: &'a CanonicalTerm<G>,
) -> (Vec<CoreType>, &'a CanonicalTerm<G>) {
    let mut tys = Vec::new();
    while let CanonicalTerm::Exists(ty, b) = term {
        if tys.len() >= MAX_MULTI_EXISTS {
            break;
        }
        tys.push(ty.clone());
        term = b.as_ref();
    }
    (tys, term)
}

fn flatten_conj_atoms<'a, G>(term: &'a CanonicalTerm<G>, out: &mut Vec<&'a CanonicalTerm<G>>) {
    let mut stack = vec![term];
    while let Some(cur) = stack.pop() {
        if out.len() >= MAX_CONJ_ATOMS {
            break;
        }
        if let Some((_, a, b)) = extract_conj(cur) {
            stack.push(b);
            stack.push(a);
        } else {
            out.push(cur);
        }
    }
}

fn collect_hyp_atoms<'a, G: Clone + Ord>(ctx: &'a ProofContext<G>) -> Vec<&'a CanonicalTerm<G>> {
    let mut out = Vec::new();
    for h in ctx.hypotheses().iter().rev() {
        let mut stack = vec![h.term()];
        while let Some(cur) = stack.pop() {
            if out.len() >= MAX_HYP_ATOMS {
                return out;
            }
            if let CanonicalTerm::And(a, b) = cur {
                stack.push(b.as_ref());
                stack.push(a.as_ref());
            } else {
                out.push(cur);
            }
        }
    }
    out
}

fn collect_bound_slots<G>(term: &CanonicalTerm<G>, k: usize, out: &mut Vec<usize>) -> bool {
    let mut ok = true;
    crate::dag::scoped(term, 0, |node, d| {
        if let CanonicalTerm::Bound(i) = node {
            if *i >= d {
                let rel = *i - d;
                if rel < k {
                    let slot = k - 1 - rel;
                    if !out.contains(&slot) {
                        out.push(slot);
                    }
                }
            }
        }
        if matches!(
            node,
            CanonicalTerm::Lam(..) | CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..)
        ) {
            ok = false;
            return None;
        }
        Some(())
    });
    ok
}

fn match_rigid_term<G: Clone + Eq>(
    pat: &CanonicalTerm<G>,
    target: &CanonicalTerm<G>,
    k: usize,
    bindings: &mut [Option<CanonicalTerm<G>>],
) -> bool {
    use CanonicalTerm::*;
    let mut stack = Vec::new();
    let mut seen = HashSet::new();
    let mut steps = 0usize;
    let mut pair = (pat, target);
    loop {
        steps += 1;
        if steps > 1_024 {
            return false;
        }
        match pair {
            (Bound(i), t) if *i < k => {
                let Some(slot) = bindings.get_mut(k - 1 - *i) else {
                    return false;
                };
                if let Some(prev) = slot {
                    if prev != t {
                        return false;
                    }
                } else {
                    *slot = Some(t.clone());
                }
            }
            (Bound(i), Bound(j)) if *i >= k && i - k == *j => (),
            (Global(x), Global(y)) if x == y => (),
            (Intrinsic(x), Intrinsic(y)) if x == y => (),
            (OpaqueInteger(x), OpaqueInteger(y)) if x == y => (),
            (Truth, Truth) | (Falsum, Falsum) => (),
            (Not(pa), Not(ta)) => {
                if seen.insert((from_ref(pair.0), from_ref(pair.1))) {
                    pair = (pa.as_ref(), ta.as_ref());
                    continue;
                }
            }
            (App(pa, pb), App(ta, tb))
            | (And(pa, pb), And(ta, tb))
            | (Or(pa, pb), Or(ta, tb)) => {
                if seen.insert((from_ref(pair.0), from_ref(pair.1))) {
                    stack.push((pb.as_ref(), tb.as_ref()));
                    pair = (pa.as_ref(), ta.as_ref());
                    continue;
                }
            }
            (Eq(pty, pl, pr), Eq(tty, tl, tr)) if pty == tty => {
                if seen.insert((from_ref(pair.0), from_ref(pair.1))) {
                    stack.push((pr.as_ref(), tr.as_ref()));
                    pair = (pl.as_ref(), tl.as_ref());
                    continue;
                }
            }
            _ => return false,
        }
        let Some(next) = stack.pop() else {
            return true;
        };
        pair = next;
    }
}

fn subst_bindings<G: Clone>(
    term: &CanonicalTerm<G>,
    k: usize,
    bindings: &[Option<CanonicalTerm<G>>],
) -> Option<CanonicalTerm<G>> {
    crate::dag::scoped_replace(term, 0, |node, d| {
        if let CanonicalTerm::Bound(i) = node {
            if *i >= d {
                let rel = *i - d;
                if rel < k {
                    let slot = k - 1 - rel;
                    let w = bindings.get(slot).and_then(Option::as_ref).ok_or(())?;
                    return Ok(Some(if d == 0 {
                        w.clone()
                    } else {
                        felix_core::shift_canonical(d, 0, w)
                    }));
                }
                return Ok(Some(CanonicalTerm::Bound(*i - k)));
            }
        }
        Ok(None)
    })
}

fn validate_new_bindings<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ex_tys: &[CoreType],
    before: &[Option<CanonicalTerm<G>>],
    after: &[Option<CanonicalTerm<G>>],
) -> bool {
    for (slot, (old, new)) in before.iter().zip(after.iter()).enumerate() {
        if old.is_none() {
            if let Some(w) = new {
                let Ok(sc) = ctx.scoped_term(w) else {
                    return false;
                };
                if sc.core_type() != &ex_tys[slot] {
                    return false;
                }
            }
        }
    }
    true
}

fn match_atom_against_hyps<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ex_tys: &[CoreType],
    pat: &CanonicalTerm<G>,
    hyp_atoms: &[&CanonicalTerm<G>],
    bindings: &[Option<CanonicalTerm<G>>],
    limit: usize,
) -> Vec<Vec<Option<CanonicalTerm<G>>>> {
    let k = ex_tys.len();
    let mut out: Vec<Vec<Option<CanonicalTerm<G>>>> = Vec::new();
    let try_pair = |out: &mut Vec<Vec<Option<CanonicalTerm<G>>>>,
                        p_a: &CanonicalTerm<G>,
                        p_b: Option<&CanonicalTerm<G>>,
                        t_a: &CanonicalTerm<G>,
                        t_b: Option<&CanonicalTerm<G>>| {
        if out.len() >= limit {
            return;
        }
        let mut trial = bindings.to_vec();
        if !match_rigid_term(p_a, t_a, k, &mut trial) {
            return;
        }
        if let (Some(pb), Some(tb)) = (p_b, t_b) {
            if !match_rigid_term(pb, tb, k, &mut trial) {
                return;
            }
        }
        if validate_new_bindings(ctx, ex_tys, bindings, &trial) && !out.contains(&trial) {
            out.push(trial);
        }
    };
    for &hyp in hyp_atoms {
        if out.len() >= limit {
            break;
        }
        match (pat, hyp) {
            (
                CanonicalTerm::Eq(pty, pl, pr),
                CanonicalTerm::Eq(tty, tl, tr),
            ) if pty == tty => {
                try_pair(&mut out, pl, Some(pr), tl, Some(tr));
                try_pair(&mut out, pl, Some(pr), tr, Some(tl));
            }
            _ => {
                try_pair(&mut out, pat, None, hyp, None);
            }
        }
    }
    out
}

struct MultiExistsSpec<'a, G> {
    ex_tys: &'a [CoreType],
    direct_eqs: Vec<(usize, &'a CoreType, &'a CanonicalTerm<G>)>,
    match_atoms: Vec<(&'a CanonicalTerm<G>, Vec<usize>)>,
    hyp_atoms: Vec<&'a CanonicalTerm<G>>,
}

fn propagate_unique<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    spec: &MultiExistsSpec<'_, G>,
    bindings: &mut Vec<Option<CanonicalTerm<G>>>,
) {
    let k = spec.ex_tys.len();
    for _ in 0..(k + 2) {
        let mut changed = false;
        // Prioritize hypothesis-backed rigid matches first so concrete witnesses from
        // `work_ctx` take precedence over synthetic `direct_eq` definitions. Skip atoms
        // with 0 hypothesis matches (they may be derived conjuncts proved after witness
        // instantiation, e.g. via `refl` or `superposition`).
        for (pat, slots) in &spec.match_atoms {
            if !slots.iter().any(|&s| bindings[s].is_none()) {
                continue;
            }
            let cands =
                match_atom_against_hyps(ctx, spec.ex_tys, pat, &spec.hyp_atoms, bindings, 2);
            if cands.len() == 1 {
                *bindings = cands.into_iter().next().unwrap();
                changed = true;
            }
        }
        if !changed {
            for &(slot, eq_ty, rhs) in &spec.direct_eqs {
                if bindings[slot].is_some() || eq_ty != &spec.ex_tys[slot] {
                    continue;
                }
                if let Some(w) = subst_bindings(rhs, k, bindings) {
                    if ctx
                        .scoped_term(&w)
                        .ok()
                        .is_some_and(|sc| sc.core_type() == &spec.ex_tys[slot])
                    {
                        bindings[slot] = Some(w);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn search_multi_witnesses<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    spec: &MultiExistsSpec<'_, G>,
    mut bindings: Vec<Option<CanonicalTerm<G>>>,
    max_tuples: usize,
    max_bt_steps: usize,
    bt_steps: &mut usize,
    seen: &mut BTreeSet<Vec<CanonicalTerm<G>>>,
    results: &mut Vec<Vec<CanonicalTerm<G>>>,
) {
    if results.len() >= max_tuples || *bt_steps >= max_bt_steps {
        return;
    }
    propagate_unique(ctx, spec, &mut bindings);
    if bindings.iter().all(Option::is_some) {
        let tuple: Vec<CanonicalTerm<G>> = bindings.into_iter().map(Option::unwrap).collect();
        if seen.insert(tuple.clone()) {
            results.push(tuple);
        }
        return;
    }
    let mut best: Option<Vec<Vec<Option<CanonicalTerm<G>>>>> = None;
    for (pat, slots) in &spec.match_atoms {
        if !slots.iter().any(|&s| bindings[s].is_none()) {
            continue;
        }
        let cands = match_atom_against_hyps(
            ctx,
            spec.ex_tys,
            pat,
            &spec.hyp_atoms,
            &bindings,
            MAX_WITNESS_CANDS + 1,
        );
        if cands.is_empty() {
            continue;
        }
        if cands.len() <= MAX_WITNESS_CANDS
            && best.as_ref().is_none_or(|b| cands.len() < b.len())
        {
            best = Some(cands);
        }
    }
    let Some(cands) = best else {
        return;
    };
    for next in cands {
        if results.len() >= max_tuples || *bt_steps >= max_bt_steps {
            break;
        }
        *bt_steps += 1;
        search_multi_witnesses(
            ctx,
            spec,
            next,
            max_tuples,
            max_bt_steps,
            bt_steps,
            seen,
            results,
        );
    }
}

fn find_multi_exists_witnesses<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ex_tys: &[CoreType],
    inner: &CanonicalTerm<G>,
    max_tuples: usize,
    max_bt_steps: usize,
) -> Vec<Vec<CanonicalTerm<G>>> {
    let k = ex_tys.len();
    if k < 2 || k > MAX_MULTI_EXISTS || ctx.hypotheses().is_empty() {
        return Vec::new();
    }
    let mut conj_atoms = Vec::new();
    flatten_conj_atoms(inner, &mut conj_atoms);
    if conj_atoms.len() < 2 {
        return Vec::new();
    }
    let hyp_atoms = collect_hyp_atoms(ctx);
    if hyp_atoms.is_empty() {
        return Vec::new();
    }
    let mut direct_eqs: Vec<(usize, &CoreType, &CanonicalTerm<G>)> = Vec::new();
    let mut match_atoms: Vec<(&CanonicalTerm<G>, Vec<usize>)> = Vec::new();
    for &atom in &conj_atoms {
        if let CanonicalTerm::Eq(eq_ty, l, r) = atom {
            if let CanonicalTerm::Bound(bi) = l.as_ref() {
                if *bi < k {
                    let slot = k - 1 - *bi;
                    let mut rhs_slots = Vec::new();
                    if collect_bound_slots(r, k, &mut rhs_slots) && !rhs_slots.contains(&slot) {
                        direct_eqs.push((slot, eq_ty, r.as_ref()));
                    }
                }
            }
            if let CanonicalTerm::Bound(bi) = r.as_ref() {
                if *bi < k {
                    let slot = k - 1 - *bi;
                    let mut lhs_slots = Vec::new();
                    if collect_bound_slots(l, k, &mut lhs_slots) && !lhs_slots.contains(&slot) {
                        direct_eqs.push((slot, eq_ty, l.as_ref()));
                    }
                }
            }
        }
        let is_rigid_matchable = match atom {
            CanonicalTerm::App(..) => !matches!(atom.application_spine().0, CanonicalTerm::Bound(_)),
            CanonicalTerm::Eq(_, l, r) => {
                !matches!(
                    (l.as_ref(), r.as_ref()),
                    (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) if *a < k && *b < k
                )
            }
            CanonicalTerm::Or(..) => true,
            CanonicalTerm::Not(inner_n) => matches!(
                inner_n.as_ref(),
                CanonicalTerm::App(..)
                    | CanonicalTerm::Eq(..)
                    | CanonicalTerm::Or(..)
                    | CanonicalTerm::And(..)
            ),
            _ => false,
        };
        if !is_rigid_matchable {
            continue;
        }
        let mut slots = Vec::new();
        if collect_bound_slots(atom, k, &mut slots) && !slots.is_empty() {
            match_atoms.push((atom, slots));
        }
    }
    if match_atoms.is_empty() && direct_eqs.is_empty() {
        return Vec::new();
    }
    let spec = MultiExistsSpec {
        ex_tys,
        direct_eqs,
        match_atoms,
        hyp_atoms,
    };
    let mut bt_steps = 0usize;
    let mut seen = BTreeSet::new();
    let mut results = Vec::new();
    search_multi_witnesses(
        ctx,
        &spec,
        vec![None; k],
        max_tuples,
        max_bt_steps,
        &mut bt_steps,
        &mut seen,
        &mut results,
    );
    results
}

pub(super) fn has_multi_exists_witnesses<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
) -> bool {
    let (ex_tys, inner) = peel_exists_prefix(goal);
    ex_tys.len() >= 2
        && extract_conj(inner).is_some()
        && !find_multi_exists_witnesses(ctx, &ex_tys, inner, 1, 64).is_empty()
}

impl<G: Clone + Ord> Branch<'_, '_, G> {
    fn try_split_multi_exists(
        &self,
        ex_tys: &[CoreType],
        inner: &CanonicalTerm<G>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> Option<EngineResult<G>> {
        let tuples = find_multi_exists_witnesses(
            &self.work_ctx,
            ex_tys,
            inner,
            MAX_WITNESS_TUPLES,
            256,
        );
        if tuples.is_empty() {
            return None;
        }
        let k = ex_tys.len();
        let total_cap = crate::engines::percent(budget.remaining_work(), 45).max(1);
        let mut cap_left = total_cap;
        let mut work_acc = 0usize;
        let mut clauses_acc = 0usize;
        let n_tuples = tuples.len();
        for (ti, witnesses) in tuples.into_iter().enumerate() {
            if cap_left == 0 || budget.remaining_work() == 0 {
                break;
            }
            let witness_scs: Option<Vec<ScopedCheckedCore<G>>> = witnesses
                .iter()
                .enumerate()
                .map(|(i, w)| {
                    self.work_ctx
                        .scoped_term(w)
                        .ok()
                        .filter(|sc| sc.core_type() == &ex_tys[i])
                })
                .collect();
            let Some(witness_scs) = witness_scs else {
                continue;
            };
            let mut cur = self.work_goal.term().clone();
            let mut step_bodies = Vec::with_capacity(k);
            let mut peel_ok = true;
            for w in &witnesses {
                let CanonicalTerm::Exists(ty, b) = &cur else {
                    peel_ok = false;
                    break;
                };
                let b_ctx = self.work_ctx.extend_binder(ty.clone());
                let Ok(b_sc) = b_ctx.scoped_term(b) else {
                    peel_ok = false;
                    break;
                };
                step_bodies.push(b_sc);
                cur = felix_core::instantiate_canonical(w, b);
            }
            if !peel_ok || step_bodies.len() != k {
                continue;
            }
            let Ok(inst_sc) = self.work_ctx.scoped_term(&cur) else {
                continue;
            };
            let rem_tuples = n_tuples - ti;
            let try_cap = if rem_tuples == 1 {
                cap_left
            } else {
                crate::engines::percent(cap_left, 60).max(1)
            }
            .min(budget.remaining_work());
            let before = budget.remaining_work();
            let mut rec_ex = reconstructor.clone();
            let outcome = budget.run_capped(try_cap, |child| {
                solve_decomposed(
                    &self.work_ctx,
                    &inst_sc,
                    self.root_problem,
                    self.depth + 1,
                    self.goal_unfolds,
                    &self.unpacked_ex_hyps,
                    &self.unfolded_hyps,
                    child,
                    &mut rec_ex,
                )
            });
            let spent = before.saturating_sub(budget.remaining_work());
            cap_left = cap_left.saturating_sub(spent);
            match outcome {
                EngineResult::Proved {
                    proof: mut pf,
                    work_used: w1,
                    clauses_generated: c1,
                } => {
                    work_acc = work_acc.saturating_add(w1);
                    clauses_acc = clauses_acc.saturating_add(c1);
                    for i in (0..k).rev() {
                        pf = match rec_ex.prove_exists_intro_in(
                            &self.work_ctx,
                            witness_scs[i].clone(),
                            step_bodies[i].clone(),
                            pf,
                        ) {
                            Ok(next) => next,
                            Err(err) => {
                                return Some(EngineResult::Incomplete {
                                    reason: err.reason(),
                                    work_used: work_acc,
                                    clauses_generated: clauses_acc,
                                });
                            }
                        };
                    }
                    *reconstructor = rec_ex;
                    return Some(EngineResult::Proved {
                        proof: pf,
                        work_used: work_acc,
                        clauses_generated: clauses_acc,
                    });
                }
                EngineResult::Incomplete {
                    reason,
                    work_used: w1,
                    clauses_generated: c1,
                } => {
                    work_acc = work_acc.saturating_add(w1);
                    clauses_acc = clauses_acc.saturating_add(c1);
                    if reason.is_rejected() {
                        return Some(EngineResult::Incomplete {
                            reason,
                            work_used: work_acc,
                            clauses_generated: clauses_acc,
                        });
                    }
                }
            }
        }
        Some(self.solve_leaf(budget, reconstructor).with_prior(work_acc, clauses_acc))
    }

    pub(super) fn split_exists(
        &self,
        ty: &CoreType,
        body: &Arc<CanonicalTerm<G>>,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) -> EngineResult<G> {
        let (ex_tys, inner) = peel_exists_prefix(self.work_goal.term());
        if ex_tys.len() >= 2 && extract_conj(inner).is_some() {
            if let Some(res) =
                self.try_split_multi_exists(&ex_tys, inner, budget, reconstructor)
            {
                return res;
            }
        }
        let witness_opt = extract_conj(body).and_then(|(_, g_pat, rest_pat)| {
            if !matches!(rest_pat, CanonicalTerm::Forall(_, _)) {
                return None;
            }
            self.work_ctx.hypotheses().iter().find_map(|h| {
                let mut bindings = vec![None; 1];
                if match_pred_def_pattern(g_pat, h.term(), 1, &mut bindings) {
                    let w = bindings.into_iter().next().flatten()?;
                    let w_sc = self.work_ctx.scoped_term(&w).ok()?;
                    if w_sc.core_type() == ty
                        && self.work_ctx.hypotheses().iter().any(|o| {
                            matches!(o.term(), CanonicalTerm::Forall(_, _))
                                && contains_head_sym(o.term(), &w, 0)
                        })
                    {
                        return Some((w, w_sc));
                    }
                }
                None
            })
        });
        if let Some((witness, witness_sc)) = witness_opt {
            let inst_body = felix_core::instantiate_canonical(&witness, body);
            let body_ctx = self.work_ctx.extend_binder(ty.clone());
            if let (Ok(inst_sc), Ok(body_sc)) = (
                self.work_ctx.scoped_term(&inst_body),
                body_ctx.scoped_term(body),
            ) {
                let cap_ex = crate::engines::percent(budget.remaining_work(), 35).max(1);
                let mut rec_ex = reconstructor.clone();
                match budget.run_capped(cap_ex, |child| {
                    solve_decomposed(
                        &self.work_ctx,
                        &inst_sc,
                        self.root_problem,
                        self.depth + 1,
                        self.goal_unfolds,
                        &self.unpacked_ex_hyps,
                        &self.unfolded_hyps,
                        child,
                        &mut rec_ex,
                    )
                }) {
                    EngineResult::Proved {
                        proof: pf_body,
                        work_used: w1,
                        clauses_generated: c1,
                    } => {
                        match rec_ex.prove_exists_intro_in(
                            &self.work_ctx,
                            witness_sc,
                            body_sc,
                            pf_body,
                        ) {
                            Ok(pf_ex) => {
                                *reconstructor = rec_ex;
                                EngineResult::Proved {
                                    proof: pf_ex,
                                    work_used: w1,
                                    clauses_generated: c1,
                                }
                            }
                            Err(err) => EngineResult::Incomplete {
                                reason: err.reason(),
                                work_used: w1,
                                clauses_generated: c1,
                            },
                        }
                    }
                    EngineResult::Incomplete {
                        work_used: w1,
                        clauses_generated: c1,
                        ..
                    } => self.solve_leaf(budget, reconstructor).with_prior(w1, c1),
                }
            } else {
                self.solve_leaf(budget, reconstructor)
            }
        } else {
            self.solve_leaf(budget, reconstructor)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SolverBudget, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::replay_derivation;

    #[test]
    fn multi_existential_k7_rigid_witnesses_proves_and_replays() {
        let s2s = CoreType::arrow(CoreType::Set, CoreType::Set);
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let ss2p = CoreType::arrow(CoreType::Set, s2p.clone());
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=10 => Some(CoreType::Set), // constants c1..c10
            20 => Some(s2s.clone()),       // f : Set -> Set
            30..=35 => Some(s2p.clone()),  // P0..P5 : Set -> Prop
            40..=42 => Some(ss2p.clone()), // R0..R2 : Set -> Set -> Prop
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        // Extend with 1 ambient Set binder `Bound(0)` so ambient de Bruijn shifting is tested too!
        let ctx0 = root.extend_binder(CoreType::Set);
        let f = |x| CanonicalTerm::app(CanonicalTerm::Global(20), x);
        let p = |id, x| CanonicalTerm::app(CanonicalTerm::Global(id), x);
        let r = |id, x, y| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(id), x), y);
        let eq_s = |a, b| CanonicalTerm::eq_term(CoreType::Set, a, b);

        // Hypotheses in `ctx0` (ambient var is `Bound(0)`):
        // P30(c1), R40(c1, c2), Eq(f(c2), c3), P31(c4), R41(c4, Bound(0)), Eq(c5, f(c4)), P32(f(c5)), R42(c3, c6)
        let hyps = [
            p(30, CanonicalTerm::Global(1)),
            r(40, CanonicalTerm::Global(1), CanonicalTerm::Global(2)),
            eq_s(f(CanonicalTerm::Global(2)), CanonicalTerm::Global(3)),
            p(31, CanonicalTerm::Global(4)),
            r(41, CanonicalTerm::Global(4), CanonicalTerm::Bound(0)),
            eq_s(CanonicalTerm::Global(5), f(CanonicalTerm::Global(4))),
            p(32, f(CanonicalTerm::Global(5))),
            r(42, CanonicalTerm::Global(3), CanonicalTerm::Global(6)),
        ];
        let mut ctx = ctx0;
        for h in &hyps {
            let sc = ctx.scoped_term(h).unwrap();
            ctx = ctx.extend_hypothesis(sc);
        }

        // Goal (`k = 7` nested Existentials `w0..w6` = `Bound(6)..Bound(0)`, ambient = `Bound(7)`):
        // ∃w0 w1 w2 w3 w4 w5 w6.
        //   P30(w0) ∧ R40(w0, w1) ∧ (w2 = f(w1)) ∧ (w2 = c3)
        //   ∧ P31(w3) ∧ R41(w3, amb) ∧ (w4 = f(w3)) ∧ P32(f(w4)) ∧ R42(w2, w5) ∧ (w6 = f(w5))
        // Notice:
        // - w0 = c1 (from P30)
        // - w1 = c2 (from R40)
        // - w2 = c3 (from symmetric Eq(f(c2), c3) / direct w2 = f(w1))
        // - w3 = c4 (from P31 & R41(w3, amb))
        // - w4 = c5 (from Eq(c5, f(c4)) symmetric!)
        // - w5 = c6 (from R42(w2, w5))
        // - w6 = f(c6) (from direct equation w6 = f(w5)!)
        let body = CanonicalTerm::and(
            p(30, CanonicalTerm::Bound(6)),
            CanonicalTerm::and(
                r(40, CanonicalTerm::Bound(6), CanonicalTerm::Bound(5)),
                CanonicalTerm::and(
                    eq_s(CanonicalTerm::Bound(4), f(CanonicalTerm::Bound(5))),
                    CanonicalTerm::and(
                        p(31, CanonicalTerm::Bound(3)),
                        CanonicalTerm::and(
                            r(41, CanonicalTerm::Bound(3), CanonicalTerm::Bound(7)),
                            CanonicalTerm::and(
                                eq_s(CanonicalTerm::Bound(2), f(CanonicalTerm::Bound(3))),
                                CanonicalTerm::and(
                                    p(32, f(CanonicalTerm::Bound(2))),
                                    CanonicalTerm::and(
                                        r(42, CanonicalTerm::Bound(4), CanonicalTerm::Bound(1)),
                                        eq_s(CanonicalTerm::Bound(0), f(CanonicalTerm::Bound(1))),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let mut goal_term = body;
        for _ in 0..7 {
            goal_term = CanonicalTerm::exists(CoreType::Set, goal_term);
        }
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };

        assert!(
            should_attempt_tier2_multi_exists(&problem),
            "7-existential rigid conjunction must trigger Tier-2 multi-exists goal_split"
        );
        let mut b = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4_096,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 4_096);
        let EngineResult::Proved { proof, .. } = run(&problem, &mut b, &mut rec) else {
            panic!("goal_split must prove 7-existential rigid witness conjunction");
        };
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay of 7-existential proof must succeed");
        assert_eq!(rep.term(), goal.term());
    }

    #[test]
    fn multi_existential_k7_with_or_and_disjunction_conjunct_proves_and_replays() {
        // `Exists^7(And(Or(And(X0=c1 ∧ X1=c2 ∧ X2=c3), ...), ...))`
        // where the first conjunct is a 3-way disjunction matching a local hypothesis verbatim,
        // pinning X0..X2 in one step and uniquely propagating X3..X6.
        let s2p = CoreType::arrow(CoreType::Set, CoreType::Prop);
        let ss2p = CoreType::arrow(CoreType::Set, s2p.clone());
        let gt = GlobalTyping::from_lookup(move |id: &u32| match *id {
            1..=12 => Some(CoreType::Set), // c1..c12
            30..=35 => Some(s2p.clone()),  // P0..P5
            40..=45 => Some(ss2p.clone()), // R0..R5
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), gt);
        let c = CanonicalTerm::Global;
        let p = |id, x| CanonicalTerm::app(CanonicalTerm::Global(id), x);
        let r = |id, x, y| CanonicalTerm::app(CanonicalTerm::app(CanonicalTerm::Global(id), x), y);
        let eq_s = |a, b| CanonicalTerm::eq_term(CoreType::Set, a, b);

        let disj_of = |x0: CanonicalTerm<u32>, x1: CanonicalTerm<u32>, x2: CanonicalTerm<u32>| {
            let arm1 = CanonicalTerm::and(
                eq_s(x0.clone(), c(1)),
                CanonicalTerm::and(eq_s(x1.clone(), c(2)), eq_s(x2.clone(), c(3))),
            );
            let arm2 = CanonicalTerm::and(
                eq_s(x0.clone(), c(2)),
                CanonicalTerm::and(eq_s(x1.clone(), c(3)), eq_s(x2.clone(), c(1))),
            );
            let arm3 = CanonicalTerm::and(
                eq_s(x0, c(3)),
                CanonicalTerm::and(eq_s(x1, c(1)), eq_s(x2, c(2))),
            );
            CanonicalTerm::or(arm1, CanonicalTerm::or(arm2, arm3))
        };

        let hyps = [
            disj_of(c(4), c(5), c(6)),
            r(40, c(4), c(7)),
            r(41, c(5), c(8)),
            r(42, c(6), c(9)),
            r(43, c(9), c(10)),
            p(30, c(10)),
        ];
        let mut ctx = root;
        for h in &hyps {
            let sc = ctx.scoped_term(h).unwrap();
            ctx = ctx.extend_hypothesis(sc);
        }

        // ∃w0..w6 (Bound(6)..Bound(0)):
        //   disj_of(w0, w1, w2) ∧ R40(w0, w3) ∧ R41(w1, w4) ∧ R42(w2, w5) ∧ R43(w5, w6) ∧ P30(w6)
        let body = CanonicalTerm::and(
            disj_of(
                CanonicalTerm::Bound(6),
                CanonicalTerm::Bound(5),
                CanonicalTerm::Bound(4),
            ),
            CanonicalTerm::and(
                r(40, CanonicalTerm::Bound(6), CanonicalTerm::Bound(3)),
                CanonicalTerm::and(
                    r(41, CanonicalTerm::Bound(5), CanonicalTerm::Bound(2)),
                    CanonicalTerm::and(
                        r(42, CanonicalTerm::Bound(4), CanonicalTerm::Bound(1)),
                        CanonicalTerm::and(
                            r(43, CanonicalTerm::Bound(1), CanonicalTerm::Bound(0)),
                            p(30, CanonicalTerm::Bound(0)),
                        ),
                    ),
                ),
            ),
        );
        let mut goal_term = body;
        for _ in 0..7 {
            goal_term = CanonicalTerm::exists(CoreType::Set, goal_term);
        }
        let goal = ctx.scoped_term(&goal_term).unwrap();
        let problem = SolverProblem {
            ctx: &ctx,
            goal: &goal,
            premises: &[],
            task_mode: SolverTaskMode::Theorem,
            import_base: 0,
        };
        assert!(
            should_attempt_tier2_multi_exists(&problem),
            "Or(And(..), ..) conjunct must match rigidly in Tier-2 multi-existential split"
        );
        let mut b = BudgetTracker::new_tier2(SolverBudget {
            max_work: 4_096,
            ..Default::default()
        });
        let mut rec = ProofReconstructor::new(&ctx, &[], 0, 4_096);
        let EngineResult::Proved { proof, .. } = run(&problem, &mut b, &mut rec) else {
            panic!("goal_split must prove 7-existential Or(And(..), ..) goal");
        };
        let rep = replay_derivation(
            ctx.foundation(),
            ctx.global_typing(),
            &[],
            ctx.types(),
            ctx.hypotheses(),
            proof.derivation(),
        )
        .expect("kernel replay of multi-existential proof must succeed");
        assert_eq!(rep.term(), goal.term());
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::{PremiseSource, SolverBudget, SolverPremise, SolverTaskMode};
    use felix_core::{checked_foundation, GlobalTyping};
    use felix_kernel::replay_derivation;

    // A(a), B(b) and D(c) select the tuple. The final conjunct requires
    // congruence, or, if C(c) is missing, the normal rule-based search.
    #[test]
    fn rigid_tuple_projects_only_available_facts_and_preserves_fallback() {
        use CanonicalTerm as T;
        use CoreType::{Prop, Set};
        let typing = GlobalTyping::from_lookup(|id: &u32| match *id {
            0..=2 => Some(Set),
            3..=5 | 7 => Some(CoreType::arrow(Set, Prop)),
            6 => Some(CoreType::arrow(Set, Set)),
            _ => None,
        });
        let root = ProofContext::root(checked_foundation().unwrap(), typing);
        let app = |id, x| T::app(T::Global(id), x);
        let term = T::exists(
            Set,
            T::exists(
                Set,
                T::exists(
                    Set,
                    T::and(
                        T::and(app(3, T::Bound(2)), app(4, T::Bound(1))),
                        T::and(app(7, T::Bound(0)), app(5, app(6, T::Bound(2)))),
                    ),
                ),
            ),
        );
        let rule = T::forall(
            Set,
            T::imp(app(3, T::Bound(0)), app(5, app(6, T::Bound(0)))),
        );
        let closed = root.scoped_term(&rule).unwrap().close().unwrap();
        let premises = [SolverPremise {
            name: "guarded",
            fact: &closed,
            source: PremiseSource::Imported,
        }];
        for complete in [false, true] {
            let mut ctx = root.clone();
            let facts = T::and(
                T::and(app(3, T::Global(0)), app(4, T::Global(1))),
                T::eq_term(Set, app(6, T::Global(0)), T::Global(2)),
            );
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&facts).unwrap());
            ctx = ctx.extend_hypothesis(ctx.scoped_term(&app(7, T::Global(2))).unwrap());
            if complete {
                ctx = ctx.extend_hypothesis(ctx.scoped_term(&app(5, T::Global(2))).unwrap());
            }
            let goal = ctx.scoped_term(&term).unwrap();
            let problem = SolverProblem {
                ctx: &ctx,
                goal: &goal,
                premises: &premises,
                task_mode: SolverTaskMode::Theorem,
                import_base: 0,
            };
            let mut budget = BudgetTracker::new_tier2(SolverBudget {
                max_work: 16384,
                ..Default::default()
            });
            let mut rec = ProofReconstructor::new(&ctx, &premises, 0, 8192);
            let early = locality::attempt_root(&problem, &mut budget, &mut rec);
            let cost = 16384 - budget.remaining_work();
            assert!((1..=8192).contains(&cost));
            if complete {
                assert!(
                    matches!(early,Some(EngineResult::Proved{work_used,clauses_generated:0,..}) if work_used==cost)
                );
            } else {
                assert!(early.is_none());
                assert_eq!(rec.proof_nodes(), 0);
            }
            let result = early.unwrap_or_else(|| run(&problem, &mut budget, &mut rec));
            let EngineResult::Proved { proof, .. } = result else {
                panic!("expected replayable proof for complete={complete}")
            };
            let used = rec.into_used_premises();
            assert_eq!(used.len(), usize::from(!complete));
            let imports: Vec<_> = used.iter().map(|&i| premises[i].fact.clone()).collect();
            let replayed = replay_derivation(
                ctx.foundation(),
                ctx.global_typing(),
                &imports,
                ctx.types(),
                ctx.hypotheses(),
                proof.derivation(),
            )
            .unwrap();
            assert_eq!(goal.term(), replayed.term());
        }
    }
}
