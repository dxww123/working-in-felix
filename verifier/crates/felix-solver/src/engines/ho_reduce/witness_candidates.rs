use super::*;

pub(super) fn gather<G: Clone + Ord>(
    work_ctx: &ProofContext<G>,
    work_goal: &ScopedCheckedCore<G>,
    problem: &SolverProblem<'_, G>,
    ex_ty: &CoreType,
    ex_body: &Arc<CanonicalTerm<G>>,
    skip_premises: &[bool],
    budget: &mut BudgetTracker,
) -> Result<Vec<CanonicalTerm<G>>, IncompleteReason> {
    let mut witness_cands: Vec<CanonicalTerm<G>> = Vec::new();
    let push_w = |out: &mut Vec<CanonicalTerm<G>>, cand: CanonicalTerm<G>| {
        if !out.contains(&cand) {
            out.push(cand);
        }
    };

    // Tier 1: Equation-guided abstraction from `ex_body` AND SInE-connected
    // universal premises/hyps `∀W:ex_ty. body(W)` (e.g. `sine_th0_ho_witness_ex_m/xl`!)
    synthesize_eq_guided_witnesses(work_ctx, ex_ty, ex_body, &mut witness_cands, budget);

    // Tier 1.5a: Impredicative Minimality Comprehension (`SEV069^6`, `SEV414^5`):
    // Scan conjuncts of `ex_body` for `∀T:ex_ty. cond(T) => ∀x_1..x_m. W @ x̄ => T @ x̄`
    // (with `W` not free in `cond(T)`) -> synthesize `λx̄. ∀T:ex_ty. cond'(T) => T @ x̄`!
    {
        let mut arg_tys = Vec::new();
        let mut ret_ty = ex_ty;
        while let CoreType::Arrow(d, c) = ret_ty {
            arg_tys.push(d.as_ref().clone());
            ret_ty = c.as_ref();
            if arg_tys.len() >= 3 {
                break;
            }
        }
        if !arg_tys.is_empty() && *ret_ty == CoreType::Prop {
            let m = arg_tys.len();
            let mut cstack = vec![ex_body.as_ref()];
            let mut seen = std::collections::HashSet::new();
            while let Some(c) = cstack.pop() {
                if !seen.insert(std::ptr::from_ref(c)) {
                    continue;
                }
                if let CanonicalTerm::And(a, b) = c {
                    cstack.push(b);
                    cstack.push(a);
                    continue;
                }
                if let CanonicalTerm::Forall(t_ty, t_body) = c {
                    if t_ty != ex_ty {
                        continue;
                    }
                    if let CanonicalTerm::Imp(cond, concl) = t_body.as_ref() {
                        if has_free_bound(cond, 1) {
                            continue;
                        }
                        // Check `concl` peels `m` binders into `(W @ args) => (T @ args)`.
                        let mut cur = concl.as_ref();
                        let mut ok = true;
                        for ty in &arg_tys {
                            if let CanonicalTerm::Forall(bty, b) = cur {
                                if bty == ty {
                                    cur = b.as_ref();
                                    continue;
                                }
                            }
                            ok = false;
                            break;
                        }
                        if !ok {
                            continue;
                        }
                        let CanonicalTerm::Imp(w_app, t_app) = cur else {
                            continue;
                        };
                        let (wh, wa) = w_app.application_spine();
                        let (th, ta) = t_app.application_spine();
                        if matches!(wh, CanonicalTerm::Bound(i) if *i == m + 1)
                            && matches!(th, CanonicalTerm::Bound(i) if *i == m)
                            && wa.len() == m
                            && ta.len() == m
                        {
                            if let Some(cond_no_w) = unshift_canonical(cond, 1, 1) {
                                let cond_shifted = felix_core::shift_canonical(m, 1, &cond_no_w);
                                let mut t_applied = CanonicalTerm::Bound(0);
                                for pos in 0..m {
                                    t_applied = CanonicalTerm::App(
                                        Arc::new(t_applied),
                                        Arc::new(CanonicalTerm::Bound(m - pos)),
                                    );
                                }
                                let mut cand = CanonicalTerm::Forall(
                                    ex_ty.clone(),
                                    Arc::new(CanonicalTerm::Imp(
                                        Arc::new(cond_shifted),
                                        Arc::new(t_applied),
                                    )),
                                );
                                for ty in arg_tys.iter().rev() {
                                    cand = CanonicalTerm::Lam(ty.clone(), Arc::new(cand));
                                }
                                if work_ctx.scoped_term(&cand).is_ok() {
                                    push_w(&mut witness_cands, cand);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Tier 2: SInE-priority-ordered closed terms of matching type (binders -> goal -> hyps -> connected premises).
    let mut credit = 0;
    let mut by_ty: TyCandMap<G> = BTreeMap::new();
    for (idx, ty) in crate::engines::patterns::outer_bindings(work_ctx.types()) {
        push_ty_cand(&mut by_ty, ty.clone(), CanonicalTerm::Bound(idx), 32);
    }
    collect_typed_terms(
        work_ctx,
        work_goal.term(),
        0,
        &mut by_ty,
        budget,
        &mut credit,
    )?;
    for h in work_ctx.hypotheses() {
        collect_typed_terms(work_ctx, h.term(), 0, &mut by_ty, budget, &mut credit)?;
        if let CanonicalTerm::Forall(ty, body) = h.term() {
            if ty == ex_ty {
                synthesize_eq_guided_witnesses(work_ctx, ex_ty, body, &mut witness_cands, budget);
            }
        }
    }
    // Imported solver facts are closed; ambient binders cannot shift a closed term.
    let emb_prems: Vec<CanonicalTerm<G>> = problem
        .premises
        .iter()
        .map(|p| p.fact.term().clone())
        .collect();
    let w_levels = compute_ho_sine_levels(
        work_ctx,
        work_goal.term(),
        &emb_prems,
        skip_premises,
        &[],
        budget,
    )?;
    let skip_cnt = skip_premises.iter().filter(|&&b| b).count();
    let active_len = emb_prems.len().saturating_sub(skip_cnt);
    let w_sine_filter = active_len >= 48
        && w_levels
            .iter()
            .enumerate()
            .any(|(ix, &l)| !skip_premises.get(ix).copied().unwrap_or(false) && l < 255);
    let mut w_prem_ixs: Vec<(u8, usize)> = (0..emb_prems.len())
        .filter(|&ix| {
            !skip_premises.get(ix).copied().unwrap_or(false)
                && (!w_sine_filter || w_levels[ix] < 255)
        })
        .map(|ix| (w_levels[ix], ix))
        .collect();
    w_prem_ixs.sort_unstable();
    for (_, ix) in w_prem_ixs {
        let emb = &emb_prems[ix];
        collect_typed_terms(work_ctx, emb, 0, &mut by_ty, budget, &mut credit)?;
        if let CanonicalTerm::Forall(ty, body) = emb {
            if ty == ex_ty {
                synthesize_eq_guided_witnesses(work_ctx, ex_ty, body, &mut witness_cands, budget);
            }
        }
    }
    // Tier 1.5b: Piecewise `ite` witness (`NUN024^1`) & Knaster–Tarski LFP/GFP (`SEV305^5/6`, `SEV312^5`)!
    {
        let set_to_set = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
        let ite_ty = CoreType::Arrow(
            Arc::new(CoreType::Prop),
            Arc::new(CoreType::Arrow(
                Arc::new(CoreType::Set),
                Arc::new(set_to_set.clone()),
            )),
        );
        if *ex_ty == set_to_set {
            if let Some(ite_fn) = by_ty.get(&ite_ty).and_then(|v| v.first()) {
                let mut pts: Vec<(CanonicalTerm<G>, CanonicalTerm<G>)> = Vec::new();
                let mut cstack = vec![ex_body.as_ref()];
                let mut seen = std::collections::HashSet::new();
                while let Some(c) = cstack.pop() {
                    if !seen.insert(std::ptr::from_ref(c)) {
                        continue;
                    }
                    match c {
                        CanonicalTerm::And(a, b) => {
                            cstack.push(b);
                            cstack.push(a);
                        }
                        CanonicalTerm::Eq(CoreType::Set, l, r) => {
                            for (lhs, rhs) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
                                if let CanonicalTerm::App(wf, arg) = lhs {
                                    if matches!(wf.as_ref(), CanonicalTerm::Bound(0)) {
                                        if let (Some(a_u), Some(r_u)) = (
                                            unshift_canonical(arg, 1, 0),
                                            unshift_canonical(rhs, 1, 0),
                                        ) {
                                            if !pts.iter().any(|(pa, _)| pa == &a_u) {
                                                pts.push((a_u, r_u));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if pts.len() >= 2 && pts.len() <= 5 {
                    let v_def = pts
                        .iter()
                        .max_by_key(|(_, v)| pts.iter().filter(|(_, v2)| v2 == v).count())
                        .map(|(_, v)| v.clone())
                        .unwrap();
                    let ite_s1 = felix_core::shift_canonical(1, 0, ite_fn);
                    let mut body = felix_core::shift_canonical(1, 0, &v_def);
                    for (t_i, v_i) in &pts {
                        if *v_i == v_def {
                            continue;
                        }
                        let cond = CanonicalTerm::Eq(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::Bound(0)),
                            Arc::new(felix_core::shift_canonical(1, 0, t_i)),
                        );
                        body = CanonicalTerm::App(
                            Arc::new(CanonicalTerm::App(
                                Arc::new(CanonicalTerm::App(
                                    Arc::new(ite_s1.clone()),
                                    Arc::new(cond),
                                )),
                                Arc::new(felix_core::shift_canonical(1, 0, v_i)),
                            )),
                            Arc::new(body),
                        );
                    }
                    let cand = CanonicalTerm::Lam(CoreType::Set, Arc::new(body));
                    if work_ctx.scoped_term(&cand).is_ok() {
                        push_w(&mut witness_cands, cand);
                    }
                }
            }
        }
        // Tier 1.5c: Explicit Hilbert Choice-Operator Functional Witness Synthesis:
        // when proving `∃f:($i>$i). ... ∀x:$i. ... Q(x, f @ x)` and the problem provides an
        // explicit choice constant `eps : ($i>$o)>$i` (e.g. Mizar `eps_ax`, HOL4 `@`, Isabelle `Eps`),
        // synthesize `λx:$i. eps @ (λy:$i. Q(x, y))` (plus domain-codomain guarded form)!
        let choice_op_ty = CoreType::Arrow(
            Arc::new(CoreType::Arrow(
                Arc::new(CoreType::Set),
                Arc::new(CoreType::Prop),
            )),
            Arc::new(CoreType::Set),
        );
        if *ex_ty == set_to_set {
            if let Some(eps_ops) = by_ty.get(&choice_op_ty) {
                let mut choice_credit = 0usize;
                let mut cod_guard: Option<CanonicalTerm<G>> = None;
                let mut spec_bodies: Vec<CanonicalTerm<G>> = Vec::new();
                let mut cstack = vec![ex_body.as_ref()];
                let mut seen = std::collections::HashSet::new();
                while let Some(c) = cstack.pop() {
                    if !seen.insert(std::ptr::from_ref(c)) || !budget.prepay(1, &mut choice_credit)
                    {
                        continue;
                    }
                    if let CanonicalTerm::And(a, b) = c {
                        cstack.push(b);
                        cstack.push(a);
                        continue;
                    }
                    if let CanonicalTerm::Forall(CoreType::Set, fb) = c {
                        // Under `[x:Set (Bound(0)), f:Set->Set (Bound(1)), ambient...]`,
                        // peel optional `Imp(guard, rest)` conditions that do not mention `f`.
                        let mut conds: Vec<&CanonicalTerm<G>> = Vec::new();
                        let mut cur = fb.as_ref();
                        while let CanonicalTerm::Imp(ant, rest) = cur {
                            if conds.len() >= 4 || has_free_bound(ant, 1) {
                                break;
                            }
                            conds.push(ant.as_ref());
                            cur = rest.as_ref();
                        }
                        if term_size_bounded(cur, 128) > 128
                            || !budget.prepay(1, &mut choice_credit)
                        {
                            continue;
                        }
                        // Replace every `f @ x` (`App(Bound(1), Bound(0))`) with fresh `y = Bound(0)`
                        // while lifting `x` to `Bound(1)` and eliminating `f` (`Bound(1)`).
                        let abstract_fx = |term: &CanonicalTerm<G>| -> Option<CanonicalTerm<G>> {
                            let mut replaced = false;
                            let mut bad_f = false;
                            let out = crate::dag::scoped_replace(term, 0, |node, loc| {
                                if let CanonicalTerm::App(fh, fa) = node {
                                    if matches!(fh.as_ref(), CanonicalTerm::Bound(fi) if *fi == loc + 1)
                                        && matches!(fa.as_ref(), CanonicalTerm::Bound(ai) if *ai == loc)
                                    {
                                        replaced = true;
                                        return Ok(Some(CanonicalTerm::Bound(loc)));
                                    }
                                }
                                if let CanonicalTerm::Bound(i) = node {
                                    if *i == loc + 1 {
                                        bad_f = true;
                                        return Err(());
                                    } else if *i == loc {
                                        return Ok(Some(CanonicalTerm::Bound(loc + 1)));
                                    }
                                    // `*i > loc + 1`: `f` removed, `y` inserted -> unchanged (`Ok(None)` preserves Arc).
                                }
                                Ok(None)
                            });
                            (!bad_f && replaced).then_some(out).flatten()
                        };
                        if let Some(q_xy) = abstract_fx(cur) {
                            // Check if `q_xy` is a pure codomain guard `g_c(y)` (no free `x = Bound(1)`).
                            if cod_guard.is_none()
                                && matches!(cur, CanonicalTerm::App(_, _))
                                && !has_free_bound(&q_xy, 1)
                            {
                                cod_guard = Some(q_xy.clone());
                            }
                            if !spec_bodies.contains(&q_xy) && spec_bodies.len() < 3 {
                                spec_bodies.push(q_xy.clone());
                            }
                            if !conds.is_empty() {
                                let mut imp_body = q_xy;
                                for cond in conds.iter().rev() {
                                    if term_size_bounded(cond, 128) <= 128 {
                                        if let Some(c_xy) = abstract_fx_no_f(cond) {
                                            imp_body = CanonicalTerm::Imp(
                                                Arc::new(c_xy),
                                                Arc::new(imp_body),
                                            );
                                        }
                                    }
                                }
                                if !spec_bodies.contains(&imp_body) && spec_bodies.len() < 4 {
                                    spec_bodies.push(imp_body);
                                }
                            }
                        }
                    }
                }
                fn abstract_fx_no_f<G: Clone>(term: &CanonicalTerm<G>) -> Option<CanonicalTerm<G>> {
                    crate::dag::scoped_replace(term, 0, |node, loc| {
                        if let CanonicalTerm::Bound(i) = node {
                            if *i == loc + 1 {
                                return Err(());
                            } else if *i == loc {
                                return Ok(Some(CanonicalTerm::Bound(loc + 1)));
                            }
                        }
                        Ok(None)
                    })
                }
                let mut all_preds = Vec::new();
                if let Some(ref cg) = cod_guard {
                    for sb in &spec_bodies {
                        if sb != cg {
                            all_preds.push(CanonicalTerm::And(
                                Arc::new(cg.clone()),
                                Arc::new(sb.clone()),
                            ));
                        }
                    }
                }
                all_preds.extend(spec_bodies);
                for eps_op in eps_ops.iter().take(2) {
                    let eps_s1 = felix_core::shift_canonical(1, 0, eps_op);
                    for pred_xy in all_preds.iter().take(4) {
                        if !budget.prepay(1, &mut choice_credit) {
                            break;
                        }
                        let cand = CanonicalTerm::Lam(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::App(
                                Arc::new(eps_s1.clone()),
                                Arc::new(CanonicalTerm::Lam(
                                    CoreType::Set,
                                    Arc::new(pred_xy.clone()),
                                )),
                            )),
                        );
                        if work_ctx.scoped_term(&cand).is_ok() {
                            push_w(&mut witness_cands, cand);
                        }
                    }
                }
            }
        }
        if let CoreType::Arrow(a_ty, cod_ty) = ex_ty {
            if **cod_ty == CoreType::Prop {
                let op_ty = CoreType::Arrow(Arc::new(ex_ty.clone()), Arc::new(ex_ty.clone()));
                if let Some(ops) = by_ty.get(&op_ty) {
                    for k_op in ops.iter().take(2) {
                        let k_s3 = felix_core::shift_canonical(3, 0, k_op);
                        let kpy = CanonicalTerm::App(
                            Arc::new(CanonicalTerm::App(
                                Arc::new(k_s3),
                                Arc::new(CanonicalTerm::Bound(1)),
                            )),
                            Arc::new(CanonicalTerm::Bound(0)),
                        );
                        let py = CanonicalTerm::App(
                            Arc::new(CanonicalTerm::Bound(1)),
                            Arc::new(CanonicalTerm::Bound(0)),
                        );
                        let px = CanonicalTerm::App(
                            Arc::new(CanonicalTerm::Bound(0)),
                            Arc::new(CanonicalTerm::Bound(1)),
                        );
                        // Knaster–Tarski LFP: `λx:A. ∀P:(A->Prop). (∀y:A. K P y => P y) => P x`
                        let lfp = CanonicalTerm::Lam(
                            a_ty.as_ref().clone(),
                            Arc::new(CanonicalTerm::Forall(
                                ex_ty.clone(),
                                Arc::new(CanonicalTerm::Imp(
                                    Arc::new(CanonicalTerm::Forall(
                                        a_ty.as_ref().clone(),
                                        Arc::new(CanonicalTerm::Imp(
                                            Arc::new(kpy.clone()),
                                            Arc::new(py.clone()),
                                        )),
                                    )),
                                    Arc::new(px.clone()),
                                )),
                            )),
                        );
                        if work_ctx.scoped_term(&lfp).is_ok() {
                            push_w(&mut witness_cands, lfp);
                        }
                        // Knaster–Tarski GFP: `λx:A. ∃P:(A->Prop). (∀y:A. P y => K P y) & P x`
                        let gfp = CanonicalTerm::Lam(
                            a_ty.as_ref().clone(),
                            Arc::new(CanonicalTerm::Exists(
                                ex_ty.clone(),
                                Arc::new(CanonicalTerm::And(
                                    Arc::new(CanonicalTerm::Forall(
                                        a_ty.as_ref().clone(),
                                        Arc::new(CanonicalTerm::Imp(Arc::new(py), Arc::new(kpy))),
                                    )),
                                    Arc::new(px),
                                )),
                            )),
                        );
                        if work_ctx.scoped_term(&gfp).is_ok() {
                            push_w(&mut witness_cands, gfp);
                        }
                    }
                }
            }
        }
    }
    if let Some(cands) = by_ty.get(ex_ty) {
        for c in cands.iter().take(8) {
            push_w(&mut witness_cands, c.clone());
        }
    }

    predicate_lifts(work_ctx, ex_ty, &mut witness_cands, budget)?;
    combinators(ex_ty, &by_ty, &mut witness_cands);
    Ok(witness_cands)
}
pub(super) fn combinators<G: Clone + Ord>(
    ex_ty: &CoreType,
    by_ty: &TyCandMap<G>,
    witness_cands: &mut Vec<CanonicalTerm<G>>,
) {
    let push_w = |out: &mut Vec<CanonicalTerm<G>>, cand: CanonicalTerm<G>| {
        if !out.contains(&cand) {
            out.push(cand);
        }
    };

    // Tier 3: Typed combinators, comprehensions, and canonical structural witnesses.
    let set_to_set = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Set));
    let set_to_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(CoreType::Prop));
    let set_set_prop = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(set_to_prop.clone()));
    let set_set_set = CoreType::Arrow(Arc::new(CoreType::Set), Arc::new(set_to_set.clone()));
    match ex_ty {
        CoreType::Arrow(a, cod) => {
            if **a == CoreType::Set && **cod == CoreType::Prop {
                // Singletons `λx. x = c`, relational slices `λx. R c x` / `R x c`,
                // Boolean combinations `P&Q`, `P|Q`, `~P`, image `λy. ∃z. f z = y & P z`!
                if let Some(sets) = by_ty.get(&CoreType::Set) {
                    for c in sets.iter().take(2) {
                        let c1 = felix_core::shift_canonical(1, 0, c);
                        push_w(
                            witness_cands,
                            CanonicalTerm::Lam(
                                CoreType::Set,
                                Arc::new(CanonicalTerm::Eq(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::Bound(0)),
                                    Arc::new(c1),
                                )),
                            ),
                        );
                    }
                    if let Some(rels) = by_ty.get(&set_set_prop) {
                        if let (Some(r), Some(c)) = (rels.first(), sets.first()) {
                            let r1 = felix_core::shift_canonical(1, 0, r);
                            let c1 = felix_core::shift_canonical(1, 0, c);
                            push_w(
                                witness_cands,
                                CanonicalTerm::Lam(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::App(
                                        Arc::new(CanonicalTerm::App(
                                            Arc::new(r1.clone()),
                                            Arc::new(c1.clone()),
                                        )),
                                        Arc::new(CanonicalTerm::Bound(0)),
                                    )),
                                ),
                            );
                            push_w(
                                witness_cands,
                                CanonicalTerm::Lam(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::App(
                                        Arc::new(CanonicalTerm::App(
                                            Arc::new(r1),
                                            Arc::new(CanonicalTerm::Bound(0)),
                                        )),
                                        Arc::new(c1),
                                    )),
                                ),
                            );
                        }
                    }
                }
                if let Some(preds) = by_ty.get(&set_to_prop) {
                    if let Some(p) = preds.first() {
                        let p1 = felix_core::shift_canonical(1, 0, p);
                        push_w(
                            witness_cands,
                            CanonicalTerm::Lam(
                                CoreType::Set,
                                Arc::new(CanonicalTerm::Not(Arc::new(CanonicalTerm::App(
                                    Arc::new(p1.clone()),
                                    Arc::new(CanonicalTerm::Bound(0)),
                                )))),
                            ),
                        );
                        if let Some(q) = preds.get(1) {
                            let q1 = felix_core::shift_canonical(1, 0, q);
                            let px = CanonicalTerm::App(
                                Arc::new(p1.clone()),
                                Arc::new(CanonicalTerm::Bound(0)),
                            );
                            let qx =
                                CanonicalTerm::App(Arc::new(q1), Arc::new(CanonicalTerm::Bound(0)));
                            push_w(
                                witness_cands,
                                CanonicalTerm::Lam(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::And(
                                        Arc::new(px.clone()),
                                        Arc::new(qx.clone()),
                                    )),
                                ),
                            );
                            push_w(
                                witness_cands,
                                CanonicalTerm::Lam(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::Or(Arc::new(px), Arc::new(qx))),
                                ),
                            );
                        }
                        // Image & Universal Preimage comprehensions (`SYO222^5`!):
                        // - Image: `λy. ∃z. f @ z = y & P @ z`
                        // - Universal Preimage: `λy. ∀z. f @ z = y => P @ z`
                        if let Some(funs) = by_ty.get(&set_to_set) {
                            if let Some(f) = funs.first() {
                                let f2 = felix_core::shift_canonical(2, 0, f);
                                let p2 = felix_core::shift_canonical(2, 0, p);
                                let fz_eq_y = CanonicalTerm::Eq(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::App(
                                        Arc::new(f2),
                                        Arc::new(CanonicalTerm::Bound(0)),
                                    )),
                                    Arc::new(CanonicalTerm::Bound(1)),
                                );
                                let pz = CanonicalTerm::App(
                                    Arc::new(p2),
                                    Arc::new(CanonicalTerm::Bound(0)),
                                );
                                push_w(
                                    witness_cands,
                                    CanonicalTerm::Lam(
                                        CoreType::Set,
                                        Arc::new(CanonicalTerm::Forall(
                                            CoreType::Set,
                                            Arc::new(CanonicalTerm::Imp(
                                                Arc::new(fz_eq_y.clone()),
                                                Arc::new(pz.clone()),
                                            )),
                                        )),
                                    ),
                                );
                                push_w(
                                    witness_cands,
                                    CanonicalTerm::Lam(
                                        CoreType::Set,
                                        Arc::new(CanonicalTerm::Exists(
                                            CoreType::Set,
                                            Arc::new(CanonicalTerm::And(
                                                Arc::new(fz_eq_y),
                                                Arc::new(pz),
                                            )),
                                        )),
                                    ),
                                );
                            }
                        }
                    }
                }
                push_w(
                    witness_cands,
                    CanonicalTerm::Lam(CoreType::Set, Arc::new(CanonicalTerm::Truth)),
                );
                push_w(
                    witness_cands,
                    CanonicalTerm::Lam(CoreType::Set, Arc::new(CanonicalTerm::Falsum)),
                );
            } else if **cod == CoreType::Prop {
                push_w(
                    witness_cands,
                    CanonicalTerm::Lam(a.as_ref().clone(), Arc::new(CanonicalTerm::Truth)),
                );
                push_w(
                    witness_cands,
                    CanonicalTerm::Lam(a.as_ref().clone(), Arc::new(CanonicalTerm::Falsum)),
                );
            } else if let CoreType::Arrow(b, cod2) = cod.as_ref() {
                if a == b && **cod2 == CoreType::Prop {
                    // Identity relation `λx:A. λy:A. x =_A y`
                    push_w(
                        witness_cands,
                        CanonicalTerm::Lam(
                            a.as_ref().clone(),
                            Arc::new(CanonicalTerm::Lam(
                                b.as_ref().clone(),
                                Arc::new(CanonicalTerm::Eq(
                                    a.as_ref().clone(),
                                    Arc::new(CanonicalTerm::Bound(1)),
                                    Arc::new(CanonicalTerm::Bound(0)),
                                )),
                            )),
                        ),
                    );
                    // Pointwise extensional equality `λf:X->Y. λg:X->Y. ∀z:X. f z =_Y g z`
                    if let CoreType::Arrow(dom_x, cod_y) = a.as_ref() {
                        push_w(
                            witness_cands,
                            CanonicalTerm::Lam(
                                a.as_ref().clone(),
                                Arc::new(CanonicalTerm::Lam(
                                    b.as_ref().clone(),
                                    Arc::new(CanonicalTerm::Forall(
                                        dom_x.as_ref().clone(),
                                        Arc::new(CanonicalTerm::Eq(
                                            cod_y.as_ref().clone(),
                                            Arc::new(CanonicalTerm::App(
                                                Arc::new(CanonicalTerm::Bound(2)),
                                                Arc::new(CanonicalTerm::Bound(0)),
                                            )),
                                            Arc::new(CanonicalTerm::App(
                                                Arc::new(CanonicalTerm::Bound(1)),
                                                Arc::new(CanonicalTerm::Bound(0)),
                                            )),
                                        )),
                                    )),
                                )),
                            ),
                        );
                    }
                    push_w(
                        witness_cands,
                        CanonicalTerm::Lam(
                            a.as_ref().clone(),
                            Arc::new(CanonicalTerm::Lam(
                                b.as_ref().clone(),
                                Arc::new(CanonicalTerm::Truth),
                            )),
                        ),
                    );
                    push_w(
                        witness_cands,
                        CanonicalTerm::Lam(
                            a.as_ref().clone(),
                            Arc::new(CanonicalTerm::Lam(
                                b.as_ref().clone(),
                                Arc::new(CanonicalTerm::Falsum),
                            )),
                        ),
                    );
                } else if *ex_ty == set_set_set {
                    // Projections `λx. λy. x`, `λx. λy. y` and swapped `λx. λy. g y x`
                    if let Some(bins) = by_ty.get(&set_set_set) {
                        for g in bins.iter().take(2) {
                            let g2 = felix_core::shift_canonical(2, 0, g);
                            push_w(
                                witness_cands,
                                CanonicalTerm::Lam(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::Lam(
                                        CoreType::Set,
                                        Arc::new(CanonicalTerm::App(
                                            Arc::new(CanonicalTerm::App(
                                                Arc::new(g2),
                                                Arc::new(CanonicalTerm::Bound(0)),
                                            )),
                                            Arc::new(CanonicalTerm::Bound(1)),
                                        )),
                                    )),
                                ),
                            );
                        }
                    }
                    push_w(
                        witness_cands,
                        CanonicalTerm::Lam(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::Lam(
                                CoreType::Set,
                                Arc::new(CanonicalTerm::Bound(1)),
                            )),
                        ),
                    );
                    push_w(
                        witness_cands,
                        CanonicalTerm::Lam(
                            CoreType::Set,
                            Arc::new(CanonicalTerm::Lam(
                                CoreType::Set,
                                Arc::new(CanonicalTerm::Bound(0)),
                            )),
                        ),
                    );
                }
            } else if a == cod {
                // Identity `λx:A. x`, constants `λx:A. c`, and compositions `λx. f (g x)`
                push_w(
                    witness_cands,
                    CanonicalTerm::Lam(a.as_ref().clone(), Arc::new(CanonicalTerm::Bound(0))),
                );
                if **a == CoreType::Set {
                    if let Some(funs) = by_ty.get(&set_to_set) {
                        if let (Some(f), Some(g)) = (funs.first(), funs.get(1)) {
                            let f1 = felix_core::shift_canonical(1, 0, f);
                            let g1 = felix_core::shift_canonical(1, 0, g);
                            push_w(
                                witness_cands,
                                CanonicalTerm::Lam(
                                    CoreType::Set,
                                    Arc::new(CanonicalTerm::App(
                                        Arc::new(f1),
                                        Arc::new(CanonicalTerm::App(
                                            Arc::new(g1),
                                            Arc::new(CanonicalTerm::Bound(0)),
                                        )),
                                    )),
                                ),
                            );
                        }
                    }
                    if let Some(sets) = by_ty.get(&CoreType::Set) {
                        for c in sets.iter().take(2) {
                            let c1 = felix_core::shift_canonical(1, 0, c);
                            push_w(
                                witness_cands,
                                CanonicalTerm::Lam(CoreType::Set, Arc::new(c1)),
                            );
                        }
                    }
                }
            }
        }
        CoreType::Prop => {
            push_w(witness_cands, CanonicalTerm::Truth);
            push_w(witness_cands, CanonicalTerm::Falsum);
        }
        CoreType::Set => {}
    }
}

pub(super) const MAX_CANDIDATES: usize = 14;

/// Lift implication to the pointwise order on predicates and to
/// preservation of a predicate by an endomorphism. The result may be
/// pointwise or universally closed. This proposes terms only; the
/// ordinary witness search must prove every instantiated conjunct.
fn predicate_lifts<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    expected: &CoreType,
    out: &mut Vec<CanonicalTerm<G>>,
    budget: &mut BudgetTracker,
) -> Result<(), IncompleteReason> {
    use CanonicalTerm as T;
    let CoreType::Arrow(arg, rest) = expected else {
        return Ok(());
    };
    let CoreType::Arrow(dom, cod) = arg.as_ref() else {
        return Ok(());
    };
    let emit = |out: &mut Vec<T<G>>, result: &CoreType, body: T<G>, binary: bool| {
        let closed = if matches!(result, CoreType::Prop) {
            T::Forall(dom.as_ref().clone(), Arc::new(body))
        } else if matches!(result, CoreType::Arrow(inp, o) if inp == dom && **o == CoreType::Prop) {
            T::Lam(dom.as_ref().clone(), Arc::new(body))
        } else {
            return;
        };
        let one = T::Lam(arg.as_ref().clone(), Arc::new(closed));
        let candidate = if binary {
            T::Lam(arg.as_ref().clone(), Arc::new(one))
        } else {
            one
        };
        if !out.contains(&candidate) {
            out.push(candidate);
        }
    };
    let mut credit = 0;
    let mut step = || {
        budget
            .prepay(1, &mut credit)
            .then_some(())
            .ok_or(IncompleteReason::BudgetExhausted)
    };
    let imp = |a: T<G>, b: T<G>| T::Imp(Arc::new(a), Arc::new(b));
    if **cod == CoreType::Prop {
        if let CoreType::Arrow(second, result) = rest.as_ref() {
            if second == arg {
                step()?;
                emit(
                    out,
                    result,
                    imp(
                        T::app(T::Bound(2), T::Bound(0)),
                        T::app(T::Bound(1), T::Bound(0)),
                    ),
                    true,
                );
            }
        }
    }
    if dom == cod {
        for (index, ty) in ctx.types().iter().enumerate() {
            if out.len() >= MAX_CANDIDATES {
                break;
            }
            step()?;
            if matches!(ty, CoreType::Arrow(input, output) if input == dom && **output == CoreType::Prop)
            {
                let Some(i) = index.checked_add(2) else {
                    continue;
                };
                let x = T::Bound(0);
                let fx = T::app(T::Bound(1), x.clone());
                emit(
                    out,
                    rest,
                    imp(T::app(T::Bound(i), x), T::app(T::Bound(i), fx)),
                    false,
                );
            }
        }
    }
    Ok(())
}
