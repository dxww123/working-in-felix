use super::*;

fn default_closed_inhabitant<G>(ty: &CoreType) -> CanonicalTerm<G> {
    match ty {
        CoreType::Set => CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty),
        CoreType::Prop => CanonicalTerm::Truth,
        CoreType::Arrow(dom, cod) => CanonicalTerm::Lam(
            dom.as_ref().clone(),
            Arc::new(default_closed_inhabitant(cod)),
        ),
    }
}

/// Prove a trivial antecedent (`⊤`, `¬⊥`, `∀x̄. A => A`, `t = t`) directly in `ctx`.
fn prove_trivial_ant<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ant: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    match ant {
        CanonicalTerm::Truth => rec.prove_truth_in(ctx).ok(),
        CanonicalTerm::Not(a) if matches!(a.as_ref(), CanonicalTerm::Falsum) => {
            let bot_sc = ctx.scoped_term(&CanonicalTerm::Falsum).ok()?;
            let ext = ctx.extend_hypothesis(bot_sc.clone());
            let h = rec.use_hypothesis_in(&ext, 0).ok()?;
            rec.prove_not_intro_in(ctx, bot_sc, h).ok()
        }
        CanonicalTerm::Eq(_, l, r) if l == r => {
            let l_sc = ctx.scoped_term(l).ok()?;
            rec.prove_refl(&l_sc).ok()
        }
        CanonicalTerm::Imp(a, b) if a == b => {
            let a_sc = ctx.scoped_term(a).ok()?;
            if *a_sc.core_type() != CoreType::Prop {
                return None;
            }
            let ext = ctx.extend_hypothesis(a_sc.clone());
            let h = rec.use_hypothesis_in(&ext, 0).ok()?;
            rec.prove_imp_intro(a_sc, h).ok()
        }
        CanonicalTerm::Forall(_, _) => {
            // Also discharge universally quantified reflexive implications `∀x_1..x_m. A => A`
            // (e.g. `∀x. X1(x) => X1(x)` when detaching `(∀x. X1(x) => X2(x)) <=> ∃e. ...`).
            let mut tys: Vec<&CoreType> = Vec::new();
            let mut cur = ant;
            while let CanonicalTerm::Forall(ty, body) = cur {
                if tys.len() >= 4 {
                    return None;
                }
                tys.push(ty);
                cur = body.as_ref();
            }
            let CanonicalTerm::Imp(a, b) = cur else {
                return None;
            };
            if a != b {
                return None;
            }
            let mut ctxs = Vec::with_capacity(tys.len() + 1);
            ctxs.push(ctx.clone());
            for ty in &tys {
                let next = ctxs.last().unwrap().extend_binder((*ty).clone());
                ctxs.push(next);
            }
            let inner = ctxs.last().unwrap();
            let a_sc = inner.scoped_term(a).ok()?;
            if *a_sc.core_type() != CoreType::Prop {
                return None;
            }
            let ext = inner.extend_hypothesis(a_sc.clone());
            let h = rec.use_hypothesis_in(&ext, 0).ok()?;
            let mut pf = rec.prove_imp_intro(a_sc, h).ok()?;
            for (outer, ty) in ctxs[..tys.len()].iter().zip(tys.iter()).rev() {
                pf = rec.prove_forall_intro_in(outer, (*ty).clone(), pf).ok()?;
            }
            Some(pf)
        }
        _ => None,
    }
}

/// Fast read-only pre-check matching `prove_ant_from_facts` with zero `ProofContext` shifts
/// or `ProofReconstructor` clones so non-matching biconditionals/implications cost O(log N).
fn can_prove_ant_from_facts<G: Clone + Ord>(
    ant: &CanonicalTerm<G>,
    shift: usize,
    facts_by_term: &BTreeMap<&CanonicalTerm<G>, FactRef>,
    depth: usize,
) -> bool {
    let is_trivial = match ant {
        CanonicalTerm::Truth => true,
        CanonicalTerm::Not(a) => matches!(a.as_ref(), CanonicalTerm::Falsum),
        CanonicalTerm::Eq(_, l, r) => l == r,
        CanonicalTerm::Imp(a, b) => a == b,
        CanonicalTerm::Forall(_, _) => {
            let mut n = 0usize;
            let mut cur = ant;
            while let CanonicalTerm::Forall(_, b) = cur {
                if n >= 4 {
                    break;
                }
                n += 1;
                cur = b.as_ref();
            }
            matches!(cur, CanonicalTerm::Imp(a, b) if a == b)
        }
        _ => false,
    };
    if is_trivial {
        return true;
    }
    if shift == 0 {
        if facts_by_term.contains_key(ant) {
            return true;
        }
    } else {
        if let Some(unsh) = unshift_canonical(ant, shift, 0) {
            if facts_by_term.contains_key(&unsh) {
                return true;
            }
        }
        let mut closed = ant.clone();
        for _ in 0..shift {
            closed = CanonicalTerm::Forall(CoreType::Set, Arc::new(closed));
        }
        if facts_by_term.contains_key(&closed) {
            return true;
        }
        // Under `shift > 0` outer `Set` binders, `ant = ∀y_1..y_m:Set. body` (`1 <= m <= 4`)
        // can be discharged from either:
        // (a) vacuous inner binders where `body` ignores `y_1..y_m`, OR
        // (b) a commuted fact `∀y_1..y_m:Set. ∀x_1..x_shift:Set. body(y, x)`!
        if matches!(ant, CanonicalTerm::Forall(CoreType::Set, _)) {
            let mut m = 0usize;
            let mut body = ant;
            while m < 4 {
                if let CanonicalTerm::Forall(CoreType::Set, b) = body {
                    m += 1;
                    body = b.as_ref();
                } else {
                    break;
                }
            }
            if let Some(body_unsh) = unshift_canonical(body, m, 0) {
                if let Some(u2) = unshift_canonical(&body_unsh, shift, 0) {
                    if facts_by_term.contains_key(&u2) {
                        return true;
                    }
                }
                let mut wrapped = body_unsh;
                for _ in 0..shift {
                    wrapped = CanonicalTerm::Forall(CoreType::Set, Arc::new(wrapped));
                }
                if facts_by_term.contains_key(&wrapped) {
                    return true;
                }
            }
            let total = m + shift;
            if let Some(swapped) = crate::dag::scoped_replace(body, 0, |node, loc| {
                if let CanonicalTerm::Bound(idx) = node {
                    if let Some(rel) = idx.checked_sub(loc) {
                        if rel < m {
                            return Ok(Some(CanonicalTerm::Bound(loc + shift + rel)));
                        } else if rel < total {
                            return Ok(Some(CanonicalTerm::Bound(loc + (rel - m))));
                        }
                    }
                }
                Ok(None)
            }) {
                let mut commuted = swapped;
                for _ in 0..total {
                    commuted = CanonicalTerm::Forall(CoreType::Set, Arc::new(commuted));
                }
                if facts_by_term.contains_key(&commuted) {
                    return true;
                }
            }
        }
    }
    if depth == 0 {
        return false;
    }
    if let CanonicalTerm::And(a, b) = ant {
        return can_prove_ant_from_facts(a, shift, facts_by_term, depth - 1)
            && can_prove_ant_from_facts(b, shift, facts_by_term, depth - 1);
    }
    if let CanonicalTerm::Imp(inner_neg, fal_outer) = ant {
        if matches!(fal_outer.as_ref(), CanonicalTerm::Falsum) {
            if let CanonicalTerm::Imp(a, b_neg) = inner_neg.as_ref() {
                if let CanonicalTerm::Imp(b, fal_inner) = b_neg.as_ref() {
                    if matches!(fal_inner.as_ref(), CanonicalTerm::Falsum) {
                        return can_prove_ant_from_facts(a, shift, facts_by_term, depth - 1)
                            && can_prove_ant_from_facts(b, shift, facts_by_term, depth - 1);
                    }
                }
            }
        }
    }
    if shift == 0 && matches!(ant, CanonicalTerm::Forall(_, _) | CanonicalTerm::Imp(_, _)) {
        let mut steps = 0usize;
        let mut m = 0usize;
        let mut r = 0usize;
        let mut cur = ant;
        while steps < 4 {
            match cur {
                CanonicalTerm::Forall(_, body) if m < 3 => {
                    steps += 1;
                    m += 1;
                    cur = body.as_ref();
                }
                CanonicalTerm::Imp(_, body) if r < 3 => {
                    steps += 1;
                    r += 1;
                    cur = body.as_ref();
                }
                _ => break,
            }
        }
        if steps > 0 {
            if m == 0 {
                if facts_by_term.contains_key(cur) {
                    return true;
                }
            } else if let Some(unsh_c) = unshift_canonical(cur, m, 0) {
                if facts_by_term.contains_key(&unsh_c) {
                    return true;
                }
            }
        }
    }
    false
}

/// Prove an antecedent `ant` in `ctx` (at `shift` additional `Set` binders above `facts_by_term`)
/// from known facts via: trivial guards, direct fact lookup, nested `And` (`prove_and_intro`) and
/// classical conjunction `((a => (b => ⊥)) => ⊥)` (up to depth 4), and weakened `∀/=>` wrappers.
fn prove_ant_from_facts<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ant: &CanonicalTerm<G>,
    shift: usize,
    facts_by_term: &BTreeMap<&CanonicalTerm<G>, FactRef>,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if let Some(pf) = prove_trivial_ant(ctx, ant, rec) {
        return Some(pf);
    }
    if shift == 0 {
        if let Some(&fref) = facts_by_term.get(ant) {
            if let Ok(pf) = materialize_fact(fref, ctx, rec) {
                return Some(pf);
            }
        }
    } else {
        if let Some(unsh) = unshift_canonical(ant, shift, 0) {
            if let Some(&fref) = facts_by_term.get(&unsh) {
                if let Ok(pf) = materialize_fact(fref, ctx, rec) {
                    return Some(pf);
                }
            }
        }
        // Also discharge `ant(x_1..x_shift)` directly from a universally quantified known fact
        // `∀x_1..x_shift:Set. ant(x_1..x_shift)` by instantiating with `Bound(shift-1)..Bound(0)`.
        let mut closed = ant.clone();
        for _ in 0..shift {
            closed = CanonicalTerm::Forall(CoreType::Set, Arc::new(closed));
        }
        if let Some(&fref) = facts_by_term.get(&closed) {
            let mut trial = rec.clone();
            let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                let mut pf = materialize_fact(fref, ctx, &mut trial)?;
                for slot in 0..shift {
                    let b_sc = ctx
                        .scoped_term(&CanonicalTerm::Bound(shift - 1 - slot))
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    pf = trial.prove_forall_elim(pf, b_sc)?;
                }
                Ok(pf)
            })();
            if let Ok(pf) = res {
                *rec = trial;
                return Some(pf);
            }
        }
        if matches!(ant, CanonicalTerm::Forall(CoreType::Set, _)) {
            let mut m = 0usize;
            let mut body = ant;
            while m < 4 {
                if let CanonicalTerm::Forall(CoreType::Set, b) = body {
                    m += 1;
                    body = b.as_ref();
                } else {
                    break;
                }
            }
            let mut inner_ctxs = Vec::with_capacity(m + 1);
            inner_ctxs.push(ctx.clone());
            for _ in 0..m {
                let next = inner_ctxs.last().unwrap().extend_binder(CoreType::Set);
                inner_ctxs.push(next);
            }
            let inner_ctx = inner_ctxs.last().unwrap();
            // (a) Vacuous inner `Set` binders (`y_1..y_m` unused in `body`).
            if let Some(body_unsh) = unshift_canonical(body, m, 0) {
                let mut vac_ref: Option<(FactRef, bool)> = None;
                if let Some(u2) = unshift_canonical(&body_unsh, shift, 0) {
                    if let Some(&fref) = facts_by_term.get(&u2) {
                        vac_ref = Some((fref, false));
                    }
                }
                if vac_ref.is_none() {
                    let mut wrapped = body_unsh;
                    for _ in 0..shift {
                        wrapped = CanonicalTerm::Forall(CoreType::Set, Arc::new(wrapped));
                    }
                    if let Some(&fref) = facts_by_term.get(&wrapped) {
                        vac_ref = Some((fref, true));
                    }
                }
                if let Some((fref, need_elim)) = vac_ref {
                    let mut trial = rec.clone();
                    let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                        let mut pf = materialize_fact(fref, inner_ctx, &mut trial)?;
                        if need_elim {
                            for slot in 0..shift {
                                let b_sc = inner_ctx
                                    .scoped_term(&CanonicalTerm::Bound(m + shift - 1 - slot))
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                pf = trial.prove_forall_elim(pf, b_sc)?;
                            }
                        }
                        for outer in inner_ctxs[..m].iter().rev() {
                            pf = trial.prove_forall_intro_in(outer, CoreType::Set, pf)?;
                        }
                        Ok(pf)
                    })();
                    if let Ok(pf) = res {
                        if pf.statement().term() == ant {
                            *rec = trial;
                            return Some(pf);
                        }
                    }
                }
            }
            // (b) Commuted `Set` binders `∀y_1..y_m:Set. ∀x_1..x_shift:Set. body(y, x)`.
            let total = m + shift;
            if let Some(swapped) = crate::dag::scoped_replace(body, 0, |node, loc| {
                if let CanonicalTerm::Bound(idx) = node {
                    if let Some(rel) = idx.checked_sub(loc) {
                        if rel < m {
                            return Ok(Some(CanonicalTerm::Bound(loc + shift + rel)));
                        } else if rel < total {
                            return Ok(Some(CanonicalTerm::Bound(loc + (rel - m))));
                        }
                    }
                }
                Ok(None)
            }) {
                let mut commuted = swapped;
                for _ in 0..total {
                    commuted = CanonicalTerm::Forall(CoreType::Set, Arc::new(commuted));
                }
                if let Some(&fref) = facts_by_term.get(&commuted) {
                    let mut trial = rec.clone();
                    let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                        let mut pf = materialize_fact(fref, inner_ctx, &mut trial)?;
                        for slot in 0..m {
                            let b_sc = inner_ctx
                                .scoped_term(&CanonicalTerm::Bound(m - 1 - slot))
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            pf = trial.prove_forall_elim(pf, b_sc)?;
                        }
                        for slot in 0..shift {
                            let b_sc = inner_ctx
                                .scoped_term(&CanonicalTerm::Bound(m + shift - 1 - slot))
                                .map_err(|_| ReconstructError::CoreCheck)?;
                            pf = trial.prove_forall_elim(pf, b_sc)?;
                        }
                        for outer in inner_ctxs[..m].iter().rev() {
                            pf = trial.prove_forall_intro_in(outer, CoreType::Set, pf)?;
                        }
                        Ok(pf)
                    })();
                    if let Ok(pf) = res {
                        if pf.statement().term() == ant {
                            *rec = trial;
                            return Some(pf);
                        }
                    }
                }
            }
        }
    }
    if depth == 0 {
        return None;
    }
    if let CanonicalTerm::And(a, b) = ant {
        let mut trial = rec.clone();
        if let (Some(a_pf), Some(b_pf)) = (
            prove_ant_from_facts(ctx, a, shift, facts_by_term, &mut trial, depth - 1),
            prove_ant_from_facts(ctx, b, shift, facts_by_term, &mut trial, depth - 1),
        ) {
            if let Ok(and_pf) = trial.prove_and_intro(a_pf, b_pf) {
                *rec = trial;
                return Some(and_pf);
            }
        }
        return None;
    }
    if let CanonicalTerm::Imp(inner_neg, fal_outer) = ant {
        if matches!(fal_outer.as_ref(), CanonicalTerm::Falsum) {
            if let CanonicalTerm::Imp(a, b_neg) = inner_neg.as_ref() {
                if let CanonicalTerm::Imp(b, fal_inner) = b_neg.as_ref() {
                    if matches!(fal_inner.as_ref(), CanonicalTerm::Falsum) {
                        let mut trial = rec.clone();
                        let res = (|| -> Option<BuiltProof<G>> {
                            let neg_sc = ctx.scoped_term(inner_neg).ok()?;
                            let ext = ctx.extend_hypothesis(neg_sc.clone());
                            let f_pf = trial.use_hypothesis_in(&ext, 0).ok()?;
                            let a_pf = prove_ant_from_facts(
                                &ext,
                                a,
                                shift,
                                facts_by_term,
                                &mut trial,
                                depth - 1,
                            )?;
                            let b_pf = prove_ant_from_facts(
                                &ext,
                                b,
                                shift,
                                facts_by_term,
                                &mut trial,
                                depth - 1,
                            )?;
                            let s1 = trial.prove_imp_elim(f_pf, a_pf).ok()?;
                            let fal_pf = trial.prove_imp_elim(s1, b_pf).ok()?;
                            trial.prove_imp_intro(neg_sc, fal_pf).ok()
                        })();
                        if let Some(pf) = res {
                            *rec = trial;
                            return Some(pf);
                        }
                        return None;
                    }
                }
            }
        }
    }
    if shift == 0 && matches!(ant, CanonicalTerm::Forall(_, _) | CanonicalTerm::Imp(_, _)) {
        let mut trial = rec.clone();
        if let Some(pf) = prove_weakened_ant(ctx, ant, facts_by_term, &mut trial) {
            *rec = trial;
            return Some(pf);
        }
    }
    None
}

/// Prove an antecedent `ant` of the form `∀x_1..x_m. P_1 => ... => P_r => C` (`m + r >= 1`,
/// `m <= 3`, `r <= 3`) whenever `unshift_canonical(C, m, 0)` is directly present in
/// `facts_by_term` (e.g. vacuous `∀Xs1:Set. cwral(...)` in Metamath or constant-lambda type
/// guards in Lean4).
fn prove_weakened_ant<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ant: &CanonicalTerm<G>,
    facts_by_term: &BTreeMap<&CanonicalTerm<G>, FactRef>,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    enum Step<'a, G> {
        Forall(&'a CoreType),
        Imp(&'a CanonicalTerm<G>),
    }
    let mut steps = Vec::new();
    let mut m = 0usize;
    let mut r = 0usize;
    let mut cur = ant;
    while steps.len() < 4 {
        match cur {
            CanonicalTerm::Forall(ty, body) if m < 3 => {
                steps.push(Step::Forall(ty));
                m += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(p, body) if r < 3 => {
                steps.push(Step::Imp(p.as_ref()));
                r += 1;
                cur = body.as_ref();
            }
            _ => break,
        }
    }
    if steps.is_empty() {
        return None;
    }
    let unsh_c = if m == 0 {
        cur.clone()
    } else {
        unshift_canonical(cur, m, 0)?
    };
    let c_ref = facts_by_term.get(&unsh_c)?;

    enum Frame<G> {
        Forall(ProofContext<G>, CoreType),
        Imp(ScopedCheckedCore<G>),
    }
    let mut cur_ctx = ctx.clone();
    let mut frames = Vec::with_capacity(steps.len());
    for step in steps {
        match step {
            Step::Forall(ty) => {
                let outer = cur_ctx.clone();
                cur_ctx = cur_ctx.extend_binder(ty.clone());
                frames.push(Frame::Forall(outer, ty.clone()));
            }
            Step::Imp(p) => {
                let p_sc = cur_ctx.scoped_term(p).ok()?;
                cur_ctx = cur_ctx.extend_hypothesis(p_sc.clone());
                frames.push(Frame::Imp(p_sc));
            }
        }
    }
    let mut pf = materialize_fact(*c_ref, &cur_ctx, rec).ok()?;
    for frame in frames.into_iter().rev() {
        pf = match frame {
            Frame::Forall(outer, ty) => rec.prove_forall_intro_in(&outer, ty, pf).ok()?,
            Frame::Imp(p_sc) => rec.prove_imp_intro(p_sc, pf).ok()?,
        };
    }
    (pf.statement().term() == ant).then_some(pf)
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum HeadSym<G> {
    Global(G),
    Intrinsic(CoreIntrinsicTag),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum HornHead<G> {
    Pred(HeadSym<G>),
    EqSide(HeadSym<G>),
    EqAny,
}

#[derive(Clone, Copy)]
enum HornStep {
    Forall,
    Imp,
}

#[derive(Clone)]
struct HornRule<'a, G> {
    source: FactRef,
    steps: Vec<HornStep>,
    num_vars: usize,
    num_imps: usize,
    head: &'a CanonicalTerm<G>,
}

struct HornIndex<'a, G> {
    by_head: BTreeMap<HornHead<G>, Vec<HornRule<'a, G>>>,
}

fn head_sym<G: Clone>(term: &CanonicalTerm<G>) -> Option<HeadSym<G>> {
    match term.application_spine().0 {
        CanonicalTerm::Global(g) => Some(HeadSym::Global(g.clone())),
        CanonicalTerm::Intrinsic(tag) => Some(HeadSym::Intrinsic(*tag)),
        _ => None,
    }
}

fn horn_keys<G: Clone + Eq>(term: &CanonicalTerm<G>) -> Vec<HornHead<G>> {
    match term {
        CanonicalTerm::App(_, _) => head_sym(term)
            .map(|s| vec![HornHead::Pred(s)])
            .unwrap_or_default(),
        CanonicalTerm::Eq(CoreType::Set, l, r) => {
            let mut out = Vec::with_capacity(2);
            if let Some(sl) = head_sym(l) {
                out.push(HornHead::EqSide(sl));
            }
            if let Some(sr) = head_sym(r) {
                let k = HornHead::EqSide(sr);
                if !out.contains(&k) {
                    out.push(k);
                }
            }
            if out.is_empty() {
                out.push(HornHead::EqAny);
            }
            out
        }
        _ => Vec::new(),
    }
}

fn is_horn_atom<G: Clone>(term: &CanonicalTerm<G>) -> bool {
    match term {
        CanonicalTerm::App(_, _) => head_sym(term).is_some(),
        CanonicalTerm::Eq(CoreType::Set, _, _) => true,
        _ => false,
    }
}

fn all_prefix_vars_in_term<G>(term: &CanonicalTerm<G>, num_vars: usize) -> bool {
    if num_vars == 0 {
        return true;
    }
    let mut seen = vec![false; num_vars];
    crate::dag::scoped(term, 0, |node, d| {
        if let CanonicalTerm::Bound(i) = node {
            if let Some(rel) = i.checked_sub(d) {
                if rel < num_vars {
                    seen[num_vars - 1 - rel] = true;
                }
            }
        }
        Some(())
    });
    seen.into_iter().all(|b| b)
}

fn try_extract_horn_rule<'a, G: Clone + Eq>(
    source: FactRef,
    formula: &'a CanonicalTerm<G>,
) -> Option<(Vec<HornHead<G>>, HornRule<'a, G>)> {
    let mut steps = Vec::new();
    let mut num_vars = 0usize;
    let mut num_imps = 0usize;
    let mut cur = formula;
    while steps.len() < 10 {
        match cur {
            CanonicalTerm::Forall(CoreType::Set, b) if num_vars < 6 => {
                steps.push(HornStep::Forall);
                num_vars += 1;
                cur = b.as_ref();
            }
            CanonicalTerm::Imp(_, b) if num_imps < 4 => {
                steps.push(HornStep::Imp);
                num_imps += 1;
                cur = b.as_ref();
            }
            _ => break,
        }
    }
    if steps.is_empty() || term_size_bounded(cur, 64) > 64 {
        return None;
    }
    let keys = horn_keys(cur);
    if keys.is_empty() || !all_prefix_vars_in_term(cur, num_vars) {
        return None;
    }
    Some((
        keys,
        HornRule {
            source,
            steps,
            num_vars,
            num_imps,
            head: cur,
        },
    ))
}

impl<'a, G: Clone + Ord> HornIndex<'a, G> {
    /// Extract and cap (<= 16 per head) immutable premise Horn rules once per `detach_implications`.
    fn build_premise_buckets(
        round: &'a Round<G>,
    ) -> BTreeMap<HornHead<G>, Vec<HornRule<'a, G>>> {
        let mut by_head: BTreeMap<HornHead<G>, Vec<HornRule<'a, G>>> = BTreeMap::new();
        for (p_ix, emb) in round.embedded_premises.iter().enumerate() {
            let fref = FactRef::Premise(p_ix);
            if !round.is_connected(fref) {
                continue;
            }
            if let Some((keys, rule)) = try_extract_horn_rule(fref, emb) {
                for key in keys {
                    by_head.entry(key).or_default().push(rule.clone());
                }
            }
        }
        for rules in by_head.values_mut() {
            rules.sort_by_key(|r| r.num_imps);
            rules.truncate(16);
        }
        by_head
    }

    /// Merge pre-extracted premise buckets with current local hypothesis rules (<= 16 hyps + <= 16
    /// premises per head key) so generated HO lemmas never evict original theory Horn axioms.
    fn build_with_hyps<'b>(
        prem_buckets: &BTreeMap<HornHead<G>, Vec<HornRule<'a, G>>>,
        hyp_facts: &'b [(FactRef, CanonicalTerm<G>)],
    ) -> HornIndex<'b, G>
    where
        'a: 'b,
    {
        let mut hyp_by_head: BTreeMap<HornHead<G>, Vec<HornRule<'b, G>>> = BTreeMap::new();
        for (fref, term) in hyp_facts {
            if let Some((keys, rule)) = try_extract_horn_rule(*fref, term) {
                for key in keys {
                    hyp_by_head.entry(key).or_default().push(rule.clone());
                }
            }
        }
        let mut by_head: BTreeMap<HornHead<G>, Vec<HornRule<'b, G>>> = BTreeMap::new();
        for (k, prems) in prem_buckets {
            by_head.insert(k.clone(), prems.clone());
        }
        for (k, mut hyps) in hyp_by_head {
            hyps.sort_by_key(|r| r.num_imps);
            hyps.truncate(16);
            let entry = by_head.entry(k).or_default();
            entry.extend(hyps);
            entry.sort_by_key(|r| r.num_imps);
        }
        HornIndex { by_head }
    }
}

fn can_try_horn_ant<G: Clone>(ant: &CanonicalTerm<G>, require_forall: bool) -> bool {
    let mut steps = 0usize;
    let mut m = 0usize;
    let mut r = 0usize;
    let mut cur = ant;
    while steps < 6 {
        match cur {
            CanonicalTerm::Forall(CoreType::Set, b) if m < 3 => {
                steps += 1;
                m += 1;
                cur = b.as_ref();
            }
            CanonicalTerm::Imp(_, b) if r < 3 => {
                steps += 1;
                r += 1;
                cur = b.as_ref();
            }
            _ => break,
        }
    }
    // Restrict initial Horn backward-chaining inside `ho_reduce` to universally quantified guards
    // (`m >= 1`, e.g. `∀x:Set. g1(x) => g0(...)` from HO congruence lemmas) so plain ground FO
    // antecedents never scan large premise libraries; secondary guards during an active Horn
    // peel (`!require_forall`) may be ground (`m == 0`).
    (!require_forall || m >= 1) && (matches!(cur, CanonicalTerm::And(_, _)) || is_horn_atom(cur))
}

/// Bounded first-order Horn backward-chaining antecedent prover (`depth <= 4`):
/// opens leading `∀x:Set` / `H =>` frames in `ant` and proves the inner goal atom(s)
/// from local assumptions and indexed `HornRule`s (`∀x̄. H_1 => ... => H_r => Head`),
/// kernel-replaying every step via `prove_forall_intro_in` / `prove_imp_intro` /
/// `prove_forall_elim` / `prove_imp_elim`.
#[allow(clippy::too_many_arguments)]
fn prove_horn_ant<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    ant: &CanonicalTerm<G>,
    extra_binders: usize,
    horn_index: &HornIndex<'_, G>,
    facts_by_term: &BTreeMap<&CanonicalTerm<G>, FactRef>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
    depth: usize,
    steps_left: &mut usize,
    visiting: &mut Vec<(usize, CanonicalTerm<G>)>,
) -> Option<BuiltProof<G>> {
    enum Step<'a, G> {
        Forall,
        Imp(&'a CanonicalTerm<G>),
    }
    enum Frame<G> {
        Forall(ProofContext<G>),
        Imp(ScopedCheckedCore<G>),
    }
    let mut steps = Vec::new();
    let mut m = 0usize;
    let mut r = 0usize;
    let mut cur = ant;
    while steps.len() < 6 {
        match cur {
            CanonicalTerm::Forall(CoreType::Set, body) if m < 3 => {
                steps.push(Step::Forall);
                m += 1;
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(p, body) if r < 3 => {
                steps.push(Step::Imp(p.as_ref()));
                r += 1;
                cur = body.as_ref();
            }
            _ => break,
        }
    }
    if steps.is_empty() {
        return prove_horn_goal(
            ctx,
            cur,
            extra_binders,
            horn_index,
            facts_by_term,
            rec,
            budget,
            depth,
            steps_left,
            visiting,
        );
    }
    let mut trial_rec = rec.clone();
    let mut cur_ctx = ctx.clone();
    let mut frames = Vec::with_capacity(steps.len());
    for step in steps {
        match step {
            Step::Forall => {
                let outer = cur_ctx.clone();
                cur_ctx = cur_ctx.extend_binder(CoreType::Set);
                frames.push(Frame::Forall(outer));
            }
            Step::Imp(p) => {
                let p_sc = cur_ctx.scoped_term(p).ok()?;
                cur_ctx = cur_ctx.extend_hypothesis(p_sc.clone());
                frames.push(Frame::Imp(p_sc));
            }
        }
    }
    let mut pf = prove_horn_goal(
        &cur_ctx,
        cur,
        extra_binders + m,
        horn_index,
        facts_by_term,
        &mut trial_rec,
        budget,
        depth,
        steps_left,
        visiting,
    )?;
    for frame in frames.into_iter().rev() {
        pf = match frame {
            Frame::Forall(outer) => trial_rec
                .prove_forall_intro_in(&outer, CoreType::Set, pf)
                .ok()?,
            Frame::Imp(p_sc) => trial_rec.prove_imp_intro(p_sc, pf).ok()?,
        };
    }
    if pf.statement().term() == ant {
        *rec = trial_rec;
        Some(pf)
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_horn_goal<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &CanonicalTerm<G>,
    extra_binders: usize,
    horn_index: &HornIndex<'_, G>,
    facts_by_term: &BTreeMap<&CanonicalTerm<G>, FactRef>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
    depth: usize,
    steps_left: &mut usize,
    visiting: &mut Vec<(usize, CanonicalTerm<G>)>,
) -> Option<BuiltProof<G>> {
    if let Some(pf) = prove_trivial_ant(ctx, goal, rec) {
        return Some(pf);
    }
    if let Some(ix) = ctx.hypotheses().iter().position(|h| h.term() == goal) {
        if let Ok(pf) = rec.use_hypothesis_in(ctx, ix) {
            return Some(pf);
        }
    }
    if extra_binders == 0 {
        if let Some(&fref) = facts_by_term.get(goal) {
            if let Ok(pf) = materialize_fact(fref, ctx, rec) {
                return Some(pf);
            }
        }
    } else if let Some(unsh) = unshift_canonical(goal, extra_binders, 0) {
        if let Some(&fref) = facts_by_term.get(&unsh) {
            if let Ok(pf) = materialize_fact(fref, ctx, rec) {
                return Some(pf);
            }
        }
    }
    if let CanonicalTerm::And(a, b) = goal {
        if depth == 0 {
            return None;
        }
        let mut trial = rec.clone();
        let a_pf = prove_horn_goal(
            ctx,
            a,
            extra_binders,
            horn_index,
            facts_by_term,
            &mut trial,
            budget,
            depth - 1,
            steps_left,
            visiting,
        )?;
        let b_pf = prove_horn_goal(
            ctx,
            b,
            extra_binders,
            horn_index,
            facts_by_term,
            &mut trial,
            budget,
            depth - 1,
            steps_left,
            visiting,
        )?;
        let and_pf = trial.prove_and_intro(a_pf, b_pf).ok()?;
        *rec = trial;
        return Some(and_pf);
    }
    let visit_key = (extra_binders, goal.clone());
    if depth == 0
        || *steps_left == 0
        || term_size_bounded(goal, 96) > 96
        || visiting.contains(&visit_key)
    {
        return None;
    }
    let mut lookup_keys = horn_keys(goal);
    if lookup_keys.is_empty() {
        return None;
    }
    if matches!(goal, CanonicalTerm::Eq(CoreType::Set, _, _))
        && !lookup_keys.contains(&HornHead::EqAny)
    {
        lookup_keys.push(HornHead::EqAny);
    }
    let swapped_goal = if let CanonicalTerm::Eq(CoreType::Set, l, r) = goal {
        Some(CanonicalTerm::Eq(CoreType::Set, r.clone(), l.clone()))
    } else {
        None
    };
    visiting.push(visit_key);
    let mut result = None;
    let mut seen_rule_src: BTreeSet<FactRef> = BTreeSet::new();
    'keys: for key in &lookup_keys {
        let Some(rules) = horn_index.by_head.get(key) else {
            continue;
        };
        for rule in rules {
            if *steps_left == 0 {
                break 'keys;
            }
            if !seen_rule_src.insert(rule.source) {
                continue;
            }
            let mut bindings = vec![None; rule.num_vars];
            let mut swapped = false;
            let matched = match_ho_pattern(
                rule.head,
                goal,
                rule.num_vars,
                extra_binders,
                0,
                &mut bindings,
            ) && bindings.iter().all(Option::is_some);
            let matched = if matched {
                true
            } else if let Some(ref sw) = swapped_goal {
                bindings.fill(None);
                let ok = match_ho_pattern(
                    rule.head,
                    sw,
                    rule.num_vars,
                    extra_binders,
                    0,
                    &mut bindings,
                ) && bindings.iter().all(Option::is_some);
                if ok {
                    swapped = true;
                }
                ok
            } else {
                false
            };
            if !matched {
                continue;
            }
            *steps_left -= 1;
            if !budget.consume_work(1) {
                break 'keys;
            }
            let mut trial_rec = rec.clone();
            let attempt = (|| -> Option<BuiltProof<G>> {
                let mut pf = materialize_fact(rule.source, ctx, &mut trial_rec).ok()?;
                let mut var_i = 0usize;
                for &step in &rule.steps {
                    match step {
                        HornStep::Forall => {
                            let b_term = bindings[var_i].as_ref()?;
                            let b_sc = ctx.scoped_term(b_term).ok()?;
                            if *b_sc.core_type() != CoreType::Set {
                                return None;
                            }
                            pf = trial_rec.prove_forall_elim(pf, b_sc).ok()?;
                            var_i += 1;
                        }
                        HornStep::Imp => {
                            let sub_ant = match pf.statement().term() {
                                CanonicalTerm::Imp(a, _) => a.as_ref().clone(),
                                _ => return None,
                            };
                            let sub_pf = prove_horn_ant(
                                ctx,
                                &sub_ant,
                                extra_binders,
                                horn_index,
                                facts_by_term,
                                &mut trial_rec,
                                budget,
                                depth - 1,
                                steps_left,
                                visiting,
                            )?;
                            pf = trial_rec.prove_imp_elim(pf, sub_pf).ok()?;
                        }
                    }
                }
                if swapped {
                    pf = trial_rec.prove_symm_in(ctx, pf).ok()?;
                }
                (pf.statement().term() == goal).then_some(pf)
            })();
            if let Some(pf) = attempt {
                *rec = trial_rec;
                result = Some(pf);
                break 'keys;
            }
        }
    }
    visiting.pop();
    result
}

impl<G: Clone + Ord> Reduction<G> {
    pub(super) fn detach_implications(
        &mut self,
        round: &Round<G>,
        ex_depth: usize,
        budget: &mut BudgetTracker,
        reconstructor: &mut ProofReconstructor<'_, G>,
    ) {
        // Step 3c: Vacuous `Forall` elimination on local hypotheses, biconditional modus ponens
        // (`A <=> B` + `A`/`B`), direct modus ponens, weakened/constant-conclusion antecedent
        // discharge (`∀x. (P(x) => C)` from `C`), bounded Horn backward-chaining guard discharge
        // (e.g., `∀x. g1(x) => g0(plus(f x, uminus(g x)))`), trivial-guard detachment (`⊤ => C`,
        // `¬⊥ => C`, `(⊥ => ⊥) => C`, `(t = t) => C`, including under `∀x_1..x_k:Set`), and
        // classical-conjunction `((A => (B => ⊥)) => ⊥) => C` closure across local hyps and premises!
        let embedded_set: BTreeSet<&CanonicalTerm<G>> = round.embedded_premises.iter().collect();
        let max_passes = if budget.is_tier2() { 32 } else { 12 };
        let max_horn_attempts = if budget.is_tier2() { 64 } else { 16 };
        let mut horn_emitted: BTreeSet<FactRef> = BTreeSet::new();
        let mut horn_failed: BTreeSet<FactRef> = BTreeSet::new();
        let mut prem_horn_buckets: Option<BTreeMap<HornHead<G>, Vec<HornRule<'_, G>>>> = None;
        let mut horn_attempts = 0usize;
        let mut credit = 0usize;
        for _ in 0..max_passes {
            let mut derived_mp: Option<BuiltProof<G>> = None;
            let mut facts_snap: Vec<(FactRef, CanonicalTerm<G>)> = self
                .work_ctx
                .hypotheses()
                .iter()
                .enumerate()
                .map(|(i, h)| (hyp_ref(&self.work_ctx, i), h.term().clone()))
                .collect();
            let hyp_snap_len = facts_snap.len();
            for (p_ix, emb) in round.embedded_premises.iter().enumerate() {
                if round.is_connected(FactRef::Premise(p_ix)) {
                    facts_snap.push((FactRef::Premise(p_ix), emb.clone()));
                }
            }
            if !budget.prepay(facts_snap.len().max(1), &mut credit) {
                break;
            }
            let mut facts_by_term: BTreeMap<&CanonicalTerm<G>, FactRef> = BTreeMap::new();
            for (fref, term) in &facts_snap {
                facts_by_term.entry(term).or_insert(*fref);
            }
            let mut horn_index: Option<HornIndex<'_, G>> = None;
            let already_known = |t: &CanonicalTerm<G>| -> bool {
                self.known_hyps.contains(t) || embedded_set.contains(t)
            };
            // Lazily construct `k`-binder `Set`-extended contexts (`k <= 3`) AT MOST ONCE per
            // outer pass (immutable across the inner scan), avoiding O(|facts| * |hyps|) shifts!
            let mut ext_ctxs: Vec<ProofContext<G>> = vec![self.work_ctx.clone()];
            let ensure_ext_ctxs = |ext_ctxs: &mut Vec<ProofContext<G>>, k: usize| {
                while ext_ctxs.len() <= k {
                    let next = ext_ctxs.last().unwrap().extend_binder(CoreType::Set);
                    ext_ctxs.push(next);
                }
            };
            for (imp_ref, h_t) in &facts_snap {
                // 2. Direct biconditional modus ponens (`A <=> B` + provable `A` -> `B` and `B` -> `A`),
                // including trivial/reflexive/conjunctive sides (`∀x. P x => P x`, `A & B`).
                if let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = h_t {
                    if !already_known(rhs)
                        && can_prove_ant_from_facts(lhs, 0, &facts_by_term, 2)
                    {
                        let mut trial_rec = reconstructor.clone();
                        if let Some(a_pf) = prove_ant_from_facts(
                            &self.work_ctx,
                            lhs,
                            0,
                            &facts_by_term,
                            &mut trial_rec,
                            2,
                        ) {
                            if let Ok(eq_pf) =
                                materialize_fact(*imp_ref, &self.work_ctx, &mut trial_rec)
                            {
                                if let Ok(res_pf) = trial_rec.prove_eq_mp(eq_pf, a_pf) {
                                    *reconstructor = trial_rec;
                                    derived_mp = Some(res_pf);
                                    break;
                                }
                            }
                        }
                    }
                    if !already_known(lhs)
                        && can_prove_ant_from_facts(rhs, 0, &facts_by_term, 2)
                    {
                        let mut trial_rec = reconstructor.clone();
                        if let Some(b_pf) = prove_ant_from_facts(
                            &self.work_ctx,
                            rhs,
                            0,
                            &facts_by_term,
                            &mut trial_rec,
                            2,
                        ) {
                            let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                let eq_pf =
                                    materialize_fact(*imp_ref, &self.work_ctx, &mut trial_rec)?;
                                let sym_pf = trial_rec.prove_symm_in(&self.work_ctx, eq_pf)?;
                                trial_rec.prove_eq_mp(sym_pf, b_pf)
                            })();
                            if let Ok(res_pf) = res {
                                *reconstructor = trial_rec;
                                derived_mp = Some(res_pf);
                                break;
                            }
                        }
                    }
                }
                // Also handle `∀x_1..x_k:Set. (lhs <=> rhs)` and `∀x_1..x_k:Set. (ant => concl)`
                // (`0 <= k <= 3`) when the antecedent/side is trivial (`⊤`, `¬⊥`, `∀x̄. A => A`,
                // `t = t`), directly in `facts_snap` (shifted or universally closed by `k`), or a
                // nested conjunction of known facts!
                let mut k = 0usize;
                let mut cur = h_t;
                while let CanonicalTerm::Forall(CoreType::Set, b) = cur {
                    k += 1;
                    cur = b.as_ref();
                    if k >= 3 {
                        break;
                    }
                }
                if k > 0 {
                    if let CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) = cur {
                        let mut try_quant_bicond = |side: &CanonicalTerm<G>,
                                                    target: &CanonicalTerm<G>,
                                                    forward: bool,
                                                    rec: &mut ProofReconstructor<'_, G>|
                         -> Option<BuiltProof<G>> {
                            if !can_prove_ant_from_facts(side, k, &facts_by_term, 2) {
                                return None;
                            }
                            let mut wrapped = target.clone();
                            for _ in 0..k {
                                wrapped = CanonicalTerm::Forall(CoreType::Set, Arc::new(wrapped));
                            }
                            if already_known(&wrapped) {
                                return None;
                            }
                            ensure_ext_ctxs(&mut ext_ctxs, k);
                            let inner_ctx = &ext_ctxs[k];
                            let mut trial_rec = rec.clone();
                            let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                let side_pf = prove_ant_from_facts(
                                    inner_ctx,
                                    side,
                                    k,
                                    &facts_by_term,
                                    &mut trial_rec,
                                    2,
                                )
                                .ok_or(ReconstructError::CoreCheck)?;
                                let mut pf =
                                    materialize_fact(*imp_ref, inner_ctx, &mut trial_rec)?;
                                for slot in 0..k {
                                    let b_sc = inner_ctx
                                        .scoped_term(&CanonicalTerm::Bound(k - 1 - slot))
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    pf = trial_rec.prove_forall_elim(pf, b_sc)?;
                                }
                                if !forward {
                                    pf = trial_rec.prove_symm_in(inner_ctx, pf)?;
                                }
                                pf = trial_rec.prove_eq_mp(pf, side_pf)?;
                                for outer_ctx in ext_ctxs[..k].iter().rev() {
                                    pf = trial_rec.prove_forall_intro_in(
                                        outer_ctx,
                                        CoreType::Set,
                                        pf,
                                    )?;
                                }
                                Ok(pf)
                            })();
                            if let Ok(res_pf) = res {
                                *rec = trial_rec;
                                Some(res_pf)
                            } else {
                                None
                            }
                        };
                        if let Some(res_pf) = try_quant_bicond(lhs, rhs, true, reconstructor)
                            .or_else(|| try_quant_bicond(rhs, lhs, false, reconstructor))
                        {
                            derived_mp = Some(res_pf);
                            break;
                        }
                        continue;
                    }
                }
                let CanonicalTerm::Imp(ant, concl) = cur else {
                    continue;
                };
                // If the completely unguarded conclusion `∀x_1..x_k. Base` is already known,
                // any partial or full detachment of this implication is strictly redundant.
                let mut fully_stripped = concl.as_ref();
                while let CanonicalTerm::Imp(_, next_c) = fully_stripped {
                    fully_stripped = next_c.as_ref();
                }
                let fully_wrapped = if k == 0 {
                    fully_stripped.clone()
                } else {
                    let mut w = fully_stripped.clone();
                    for _ in 0..k {
                        w = CanonicalTerm::Forall(CoreType::Set, Arc::new(w));
                    }
                    w
                };
                if already_known(&fully_wrapped) {
                    continue;
                }
                let can_direct_imp = can_prove_ant_from_facts(ant, k, &facts_by_term, 4);
                let allow_horn = !can_direct_imp
                    && matches!(imp_ref, FactRef::HypFromBottom(_))
                    && horn_attempts < max_horn_attempts
                    && !horn_emitted.contains(imp_ref)
                    && !horn_failed.contains(imp_ref)
                    && can_try_horn_ant(ant, true);
                let expected_stmt = if k == 0 {
                    concl.as_ref().clone()
                } else {
                    let mut w = concl.as_ref().clone();
                    for _ in 0..k {
                        w = CanonicalTerm::Forall(CoreType::Set, Arc::new(w));
                    }
                    w
                };
                if (k == 0 || can_direct_imp) && already_known(&expected_stmt) {
                    continue;
                }
                if can_direct_imp || allow_horn {
                    // Detach trivial guard, ground fact, nested conjunction, or Horn-provable
                    // guard chain under `k` Set binders (`k == 0` uses `ext_ctxs[0] == work_ctx`),
                    // peeling consecutive provable guards in one `CutLemma` so `∀A. G1 => G2 => G3 => C`
                    // collapses directly to `∀A. C`.
                    ensure_ext_ctxs(&mut ext_ctxs, k);
                    let inner_ctx = &ext_ctxs[k];
                    let mut trial_rec = reconstructor.clone();
                    let first_ant_pf = if can_direct_imp {
                        prove_ant_from_facts(
                            inner_ctx,
                            ant,
                            k,
                            &facts_by_term,
                            &mut trial_rec,
                            4,
                        )
                    } else {
                        horn_attempts += 1;
                        if prem_horn_buckets.is_none()
                            && !budget.prepay(round.embedded_premises.len().max(1), &mut credit)
                        {
                            break;
                        }
                        let prem_b = prem_horn_buckets
                            .get_or_insert_with(|| HornIndex::build_premise_buckets(round));
                        let idx = horn_index.get_or_insert_with(|| {
                            HornIndex::build_with_hyps(prem_b, &facts_snap[..hyp_snap_len])
                        });
                        let mut steps_left = 24usize;
                        let mut visiting = Vec::new();
                        let res = prove_horn_ant(
                            inner_ctx,
                            ant,
                            k,
                            idx,
                            &facts_by_term,
                            &mut trial_rec,
                            budget,
                            4,
                            &mut steps_left,
                            &mut visiting,
                        );
                        if res.is_none() {
                            horn_failed.insert(*imp_ref);
                        }
                        res
                    };
                    if let Some(ant_pf) = first_ant_pf {
                        let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                            let mut pf = materialize_fact(*imp_ref, inner_ctx, &mut trial_rec)?;
                            for slot in 0..k {
                                let b_sc = inner_ctx
                                    .scoped_term(&CanonicalTerm::Bound(k - 1 - slot))
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                pf = trial_rec.prove_forall_elim(pf, b_sc)?;
                            }
                            pf = trial_rec.prove_imp_elim(pf, ant_pf)?;
                            // Chain up to 5 additional consecutive provable guards in the same ctx.
                            for _ in 0..5 {
                                let next_ant = match pf.statement().term() {
                                    CanonicalTerm::Imp(a, _) => a.as_ref().clone(),
                                    _ => break,
                                };
                                let next_pf = if can_prove_ant_from_facts(
                                    &next_ant,
                                    k,
                                    &facts_by_term,
                                    4,
                                ) {
                                    prove_ant_from_facts(
                                        inner_ctx,
                                        &next_ant,
                                        k,
                                        &facts_by_term,
                                        &mut trial_rec,
                                        4,
                                    )
                                } else if matches!(imp_ref, FactRef::HypFromBottom(_))
                                    && horn_attempts < max_horn_attempts
                                    && can_try_horn_ant(&next_ant, !allow_horn)
                                {
                                    horn_attempts += 1;
                                    if prem_horn_buckets.is_none()
                                        && !budget.prepay(
                                            round.embedded_premises.len().max(1),
                                            &mut credit,
                                        )
                                    {
                                        break;
                                    }
                                    let prem_b = prem_horn_buckets.get_or_insert_with(|| {
                                        HornIndex::build_premise_buckets(round)
                                    });
                                    let idx = horn_index.get_or_insert_with(|| {
                                        HornIndex::build_with_hyps(
                                            prem_b,
                                            &facts_snap[..hyp_snap_len],
                                        )
                                    });
                                    let mut steps_left = 24usize;
                                    let mut visiting = Vec::new();
                                    prove_horn_ant(
                                        inner_ctx,
                                        &next_ant,
                                        k,
                                        idx,
                                        &facts_by_term,
                                        &mut trial_rec,
                                        budget,
                                        4,
                                        &mut steps_left,
                                        &mut visiting,
                                    )
                                } else {
                                    None
                                };
                                let Some(next_ant_pf) = next_pf else {
                                    break;
                                };
                                pf = trial_rec.prove_imp_elim(pf, next_ant_pf)?;
                            }
                            // For Horn-detached guards, only emit once ALL leading guards are
                            // discharged into an unguarded conclusion so dead congruence pairs
                            // (e.g. `cong_sum(f, g)` where `f x = g x` is unprovable) never flood
                            // `work_ctx` with half-detached Skolem-generating implications.
                            if allow_horn
                                && matches!(pf.statement().term(), CanonicalTerm::Imp(_, _))
                            {
                                return Err(ReconstructError::CoreCheck);
                            }
                            // Strip up to 4 leading vacuous `∀x:Set. B` binders (`x ∉ FV(B)`) from
                            // detached conclusions via `CoreIntrinsicTag::Empty` so constant-λ
                            // instantiated schemas (e.g. Metamath `∀Xa, Xb. ∀Xq, Xp. Xph => Eq`)
                            // immediately expose `∀Xa, Xb. Xph => Eq` for downstream matching!
                            for _ in 0..4 {
                                let is_vacuous = matches!(
                                    pf.statement().term(),
                                    CanonicalTerm::Forall(CoreType::Set, body)
                                        if unshift_canonical(body, 1, 0).is_some()
                                );
                                if !is_vacuous {
                                    break;
                                }
                                let empty_sc = inner_ctx
                                    .scoped_term(&CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty))
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                pf = trial_rec.prove_forall_elim(pf, empty_sc)?;
                            }
                            for outer_ctx in ext_ctxs[..k].iter().rev() {
                                pf = trial_rec.prove_forall_intro_in(
                                    outer_ctx,
                                    CoreType::Set,
                                    pf,
                                )?;
                            }
                            Ok(pf)
                        })();
                        match res {
                            Ok(out_pf) => {
                                if allow_horn {
                                    horn_emitted.insert(*imp_ref);
                                }
                                if !already_known(out_pf.statement().term()) {
                                    *reconstructor = trial_rec;
                                    derived_mp = Some(out_pf);
                                    break;
                                }
                            }
                            Err(_) => {
                                if allow_horn {
                                    horn_failed.insert(*imp_ref);
                                }
                            }
                        }
                    }
                    if k > 0 {
                        continue;
                    }
                }
                if k > 0 {
                    continue;
                }
                if ex_depth == 0
                    && (has_ho_quantifier(ant)
                        || (matches!(ant.as_ref(), CanonicalTerm::Forall(_, _))
                            && (has_ho_quantifier(h_t) || self.work_ctx.hypotheses().len() < 48)))
                {
                    // Parametric / Universal-Matching Modus Ponens: discharge `Imp(ant, concl)`
                    // by peeling `r = 1..=3` outer `Forall(Set, ...)` binders ONE BY ONE from any
                    // fact in `facts_snap` and matching the remaining body against `ant`!
                    let mut tries = 0usize;
                    'param_mp: for (cand_ref, cand_t) in &facts_snap {
                        let mut body = cand_t;
                        for r in 1..=3usize {
                            let CanonicalTerm::Forall(CoreType::Set, b) = body else {
                                break;
                            };
                            body = b.as_ref();
                            let mut bindings: Vec<Option<CanonicalTerm<G>>> = vec![None; r];
                            if !match_ho_pattern(body, ant, r, 0, 0, &mut bindings)
                                || !bindings.iter().all(Option::is_some)
                            {
                                continue;
                            }
                            tries += 1;
                            if tries > 8 || !budget.consume_work(1) {
                                break 'param_mp;
                            }
                            let mut trial_rec = reconstructor.clone();
                            let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                                let mut ant_pf =
                                    materialize_fact(*cand_ref, &self.work_ctx, &mut trial_rec)?;
                                for b_val in bindings.into_iter().flatten() {
                                    let b_sc = self
                                        .work_ctx
                                        .scoped_term(&b_val)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    ant_pf = trial_rec.prove_forall_elim(ant_pf, b_sc)?;
                                }
                                if ant_pf.statement().term() != ant.as_ref() {
                                    let ant_sc = self
                                        .work_ctx
                                        .scoped_term(ant)
                                        .map_err(|_| ReconstructError::CoreCheck)?;
                                    ant_pf = trial_rec.prove_convert_in(
                                        &self.work_ctx,
                                        ant_pf,
                                        &ant_sc,
                                    )?;
                                }
                                let imp_pf =
                                    materialize_fact(*imp_ref, &self.work_ctx, &mut trial_rec)?;
                                trial_rec.prove_imp_elim(imp_pf, ant_pf)
                            })();
                            if let Ok(res_pf) = res {
                                *reconstructor = trial_rec;
                                derived_mp = Some(res_pf);
                                break 'param_mp;
                            }
                        }
                    }
                }
            }
            if let Some(mp_pf) = derived_mp {
                let stmt = mp_pf.statement().clone();
                if try_extract_horn_rule(FactRef::HypFromBottom(0), stmt.term()).is_some()
                    || is_horn_atom(stmt.term())
                {
                    horn_failed.clear();
                }
                self.known_hyps.insert(stmt.term().clone());
                self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                self.wrappers.push(HoWrapper::CutLemma { stmt, pf: mp_pf });
                self.progress = true;
                continue;
            }
            // Fallback: vacuous-prefix detachment (`∀x_1..x_m. (ant => concl)`, `∀x_1..x_m. (a <=> b)`,
            // or standalone `∀x_1..x_m. φ`) on local hypotheses after direct MP so direct facts
            // fire first and un-fired vacuous implications never bloat `work_ctx`.
            for (ix, h) in self.work_ctx.hypotheses().iter().enumerate() {
                let mut cur = h.term();
                let mut vac_tys = Vec::new();
                while let CanonicalTerm::Forall(ty, body) = cur {
                    if vac_tys.len() >= 6 {
                        break;
                    }
                    if unshift_canonical(body, 1, 0).is_some() {
                        vac_tys.push(ty.clone());
                        cur = body.as_ref();
                    } else {
                        break;
                    }
                }
                if vac_tys.is_empty() {
                    continue;
                }
                let Some(unsh) = unshift_canonical(cur, vac_tys.len(), 0) else {
                    continue;
                };
                match &unsh {
                    CanonicalTerm::Imp(ant, concl) => {
                        if already_known(concl) {
                            continue;
                        }
                        let mut trial_rec = reconstructor.clone();
                        let Some(ant_pf) = prove_ant_from_facts(
                            &self.work_ctx,
                            ant,
                            0,
                            &facts_by_term,
                            &mut trial_rec,
                            4,
                        ) else {
                            continue;
                        };
                        let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                            let mut pf = trial_rec.use_hypothesis_in(&self.work_ctx, ix)?;
                            for ty in &vac_tys {
                                let wit = default_closed_inhabitant(ty);
                                let wit_sc = self
                                    .work_ctx
                                    .scoped_term(&wit)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                pf = trial_rec.prove_forall_elim(pf, wit_sc)?;
                            }
                            trial_rec.prove_imp_elim(pf, ant_pf)
                        })();
                        if let Ok(res_pf) = res {
                            *reconstructor = trial_rec;
                            derived_mp = Some(res_pf);
                            break;
                        }
                    }
                    CanonicalTerm::Eq(CoreType::Prop, lhs, rhs) => {
                        let dir = (!already_known(rhs))
                            .then(|| facts_by_term.get(lhs.as_ref()).map(|&r| (r, true)))
                            .flatten()
                            .or_else(|| {
                                (!already_known(lhs))
                                    .then(|| facts_by_term.get(rhs.as_ref()).map(|&r| (r, false)))
                                    .flatten()
                            });
                        let Some((m_ref, forward)) = dir else {
                            continue;
                        };
                        let mut trial_rec = reconstructor.clone();
                        let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                            let mut pf = trial_rec.use_hypothesis_in(&self.work_ctx, ix)?;
                            for ty in &vac_tys {
                                let wit = default_closed_inhabitant(ty);
                                let wit_sc = self
                                    .work_ctx
                                    .scoped_term(&wit)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                pf = trial_rec.prove_forall_elim(pf, wit_sc)?;
                            }
                            let m_pf = materialize_fact(m_ref, &self.work_ctx, &mut trial_rec)?;
                            if forward {
                                trial_rec.prove_eq_mp(pf, m_pf)
                            } else {
                                let sym = trial_rec.prove_symm_in(&self.work_ctx, pf)?;
                                trial_rec.prove_eq_mp(sym, m_pf)
                            }
                        })();
                        if let Ok(res_pf) = res {
                            *reconstructor = trial_rec;
                            derived_mp = Some(res_pf);
                            break;
                        }
                    }
                    _ => {
                        if already_known(&unsh) {
                            continue;
                        }
                        let mut trial_rec = reconstructor.clone();
                        let res = (|| -> Result<BuiltProof<G>, ReconstructError> {
                            let mut pf = trial_rec.use_hypothesis_in(&self.work_ctx, ix)?;
                            for ty in &vac_tys {
                                let wit = default_closed_inhabitant(ty);
                                let wit_sc = self
                                    .work_ctx
                                    .scoped_term(&wit)
                                    .map_err(|_| ReconstructError::CoreCheck)?;
                                pf = trial_rec.prove_forall_elim(pf, wit_sc)?;
                            }
                            Ok(pf)
                        })();
                        if let Ok(res_pf) = res {
                            *reconstructor = trial_rec;
                            derived_mp = Some(res_pf);
                            break;
                        }
                    }
                }
            }
            if let Some(mp_pf) = derived_mp {
                let stmt = mp_pf.statement().clone();
                self.known_hyps.insert(stmt.term().clone());
                self.work_ctx = self.work_ctx.extend_hypothesis(stmt.clone());
                self.wrappers.push(HoWrapper::CutLemma { stmt, pf: mp_pf });
                self.progress = true;
            } else {
                break;
            }
        }
    }
}
