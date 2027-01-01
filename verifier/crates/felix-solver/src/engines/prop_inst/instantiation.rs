//! Bounded quantifier instantiation. Derive instances from one snapshot,
//! committing the batch only after matching succeeds within budget.
use super::*;

const MAX_BINDERS: usize = 6;
/// Collect subterms of `term` that are closed at `sub_ctx` (no bound vars `< depth`)
/// and check their `CoreType` via `sub_ctx.scoped_term`, bucketed by `CoreType`.
pub(super) fn collect_ground_terms<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    roots: &[&CanonicalTerm<G>],
    buckets: &mut BTreeMap<CoreType, BTreeSet<CanonicalTerm<G>>>,
    total: &mut usize,
) {
    // Seed each typed bucket with local binders before scanning applications.
    for (db_idx, ty) in crate::engines::patterns::outer_bindings(sub_ctx.types()) {
        if *total >= MAX_GROUND_TERMS {
            break;
        }
        if buckets
            .entry(ty.clone())
            .or_default()
            .insert(CanonicalTerm::Bound(db_idx))
        {
            *total += 1;
        }
    }

    let mut visited = 0usize;
    let mut stack: Vec<(&CanonicalTerm<G>, usize)> = roots.iter().map(|&r| (r, 0)).collect();
    while let Some((cur, depth)) = stack.pop() {
        if *total >= MAX_GROUND_TERMS || visited >= 2_048 {
            break;
        }
        visited += 1;
        // Skip giant AST subtrees (e.g. 50KB HOL-to-FOF type-tagged terms) to avoid O(size)
        // `scoped_term` overhead during shallow front-end candidate harvesting.
        if depth == 0 && prop_term_size_bounded(cur, 129) > 128 {
            continue;
        }
        // Only atomic/application terms can ever have `CoreType::Set`; skip full typechecking
        // of large propositional connectives (`And`, `Or`, `Imp`, `Not`, `Eq`, quantifiers).
        if depth == 0
            && matches!(
                cur,
                CanonicalTerm::Bound(_)
                    | CanonicalTerm::Global(_)
                    | CanonicalTerm::Intrinsic(_)
                    | CanonicalTerm::OpaqueInteger(_)
                    | CanonicalTerm::App(_, _)
            )
        {
            if let Ok(sc) = sub_ctx.scoped_term(cur) {
                if *sc.core_type() == CoreType::Set
                    && buckets
                        .entry(CoreType::Set)
                        .or_default()
                        .insert(cur.clone())
                {
                    *total += 1;
                }
            }
        }
        match cur {
            CanonicalTerm::App(a, b)
            | CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push((a, depth));
                stack.push((b, depth));
            }
            CanonicalTerm::Not(a) => stack.push((a, depth)),
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b)
                if depth < 2 =>
            {
                stack.push((b, depth + 1));
            }
            _ => {}
        }
    }

    // Ensure `∅ : Set` is available as a fallback ground set witness when no Set term appeared.
    if buckets.get(&CoreType::Set).is_none_or(|s| s.is_empty()) {
        let empty = CanonicalTerm::Intrinsic(CoreIntrinsicTag::Empty);
        if sub_ctx.scoped_term(&empty).is_ok() {
            buckets.entry(CoreType::Set).or_default().insert(empty);
        }
    }
}

/// Extract trigger patterns from a universal body `∀x1..xk. body` for matching.
fn extract_triggers<G>(
    body: &CanonicalTerm<G>,
) -> (Vec<&CanonicalTerm<G>>, Vec<&CanonicalTerm<G>>) {
    // Returns `(forward_patterns_against_facts, backward_patterns_against_goal)`.
    let mut fwd = Vec::new();
    let mut bwd = Vec::new();
    let mut cur = body;
    while let CanonicalTerm::Imp(ant, concl) = cur {
        fwd.push(ant.as_ref());
        if let CanonicalTerm::And(l, r) = ant.as_ref() {
            fwd.push(l.as_ref());
            fwd.push(r.as_ref());
        }
        cur = concl.as_ref();
    }
    match cur {
        CanonicalTerm::Eq(CoreType::Prop, l, r) => {
            fwd.push(l.as_ref());
            fwd.push(r.as_ref());
            bwd.push(l.as_ref());
            bwd.push(r.as_ref());
        }
        CanonicalTerm::And(l, r) => {
            bwd.push(l.as_ref());
            bwd.push(r.as_ref());
            bwd.push(cur);
            if let CanonicalTerm::Imp(a, b) = l.as_ref() {
                fwd.push(a.as_ref());
                bwd.push(b.as_ref());
            }
            if let CanonicalTerm::Imp(a, b) = r.as_ref() {
                fwd.push(a.as_ref());
                bwd.push(b.as_ref());
            }
        }
        CanonicalTerm::Eq(_, l, r) => {
            bwd.push(cur);
            // Also E-match against subterms via `fwd`
            fwd.push(l.as_ref());
            fwd.push(r.as_ref());
        }
        other => {
            bwd.push(other);
        }
    }
    (fwd, bwd)
}

struct Targets<'a, G> {
    facts: &'a [CanonicalTerm<G>],
    backward: Vec<&'a CanonicalTerm<G>>,
    sets: Vec<CanonicalTerm<G>>,
}
impl<'a, G: Clone + Ord> Targets<'a, G> {
    fn new(
        sub_ctx: &ProofContext<G>,
        goal_term: &'a CanonicalTerm<G>,
        fact_snapshot: &'a [CanonicalTerm<G>],
    ) -> Self {
        let mut roots: Vec<&CanonicalTerm<G>> = Vec::with_capacity(fact_snapshot.len() + 1);
        roots.push(goal_term);
        for t in fact_snapshot {
            if !matches!(t, CanonicalTerm::Forall(_, _)) {
                roots.push(t);
            }
        }
        let mut ground_by_ty: BTreeMap<CoreType, BTreeSet<CanonicalTerm<G>>> = BTreeMap::new();
        let mut total_ground = 0usize;
        collect_ground_terms(sub_ctx, &roots, &mut ground_by_ty, &mut total_ground);

        let set_terms: Vec<CanonicalTerm<G>> = ground_by_ty
            .get(&CoreType::Set)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();

        // Collect non-quantified fact atoms and subterms for trigger matching.
        let mut targets_for_bwd: Vec<&CanonicalTerm<G>> = vec![goal_term];
        if let CanonicalTerm::Not(inner) = goal_term {
            targets_for_bwd.push(inner.as_ref());
        }
        // Also add antecedents of pending implications in `pool` so backward chaining can
        // close multi-step Horn goals (e.g. `R(c1 - c2) → goal` triggering `∀x,y. ... → R(x - y)`).
        let mut bwd_extra = 0usize;
        for t in fact_snapshot {
            if bwd_extra >= 16 {
                break;
            }
            if let CanonicalTerm::Imp(ant, _) = t {
                if !matches!(
                    ant.as_ref(),
                    CanonicalTerm::Forall(_, _)
                        | CanonicalTerm::Exists(_, _)
                        | CanonicalTerm::Falsum
                ) {
                    targets_for_bwd.push(ant.as_ref());
                    bwd_extra += 1;
                }
            }
        }

        Self {
            facts: fact_snapshot,
            backward: targets_for_bwd,
            sets: set_terms,
        }
    }
    fn apply(
        &self,
        body: &CanonicalTerm<G>,
        binder_tys: &[CoreType],
        budget: &mut BudgetTracker,
        mut try_emit: impl FnMut(&[Option<CanonicalTerm<G>>]),
    ) -> bool {
        let k = binder_tys.len();
        let (fwd_pats, bwd_pats) = extract_triggers(body);
        // Charge exactly once per pattern/target pair. A negative fact
        // supplies its inner target in the same check, as before.
        let mut match_checks = 0usize;
        let mut check = |pat: &CanonicalTerm<G>, target: &CanonicalTerm<G>, include_inner: bool| {
            match_checks += 1;
            if match_checks.is_multiple_of(16) && !budget.consume_work(1) {
                return false;
            }
            let inner = match target {
                CanonicalTerm::Not(t) if include_inner => Some(t.as_ref()),
                _ => None,
            };
            for t in std::iter::once(target).chain(inner) {
                let mut storage = [const { None }; MAX_BINDERS];
                let slots = &mut storage[..k];
                match matching::match_trigger(pat, t, slots, budget) {
                    Some(true) => try_emit(slots),
                    Some(false) => (),
                    None => return false,
                }
            }
            true
        };
        for &pat in &bwd_pats {
            for &tgt in &self.backward {
                if !check(pat, tgt, false) {
                    return false;
                }
            }
        }

        for &pat in &fwd_pats {
            if matches!(pat, CanonicalTerm::Bound(_)) {
                continue;
            }
            for other in self.facts {
                if !matches!(other, CanonicalTerm::Forall(_, _)) && !check(pat, other, true) {
                    return false;
                }
            }
            if binder_tys.iter().all(|ty| *ty == CoreType::Set) {
                for gt in &self.sets {
                    if !check(pat, gt, false) {
                        return false;
                    }
                }
            }
        }
        true
    }
}
pub(super) fn run_instantiation_wave<G: Clone + Ord>(
    sub_ctx: &ProofContext<G>,
    goal_term: &CanonicalTerm<G>,
    pool: &mut FactPool<G>,
    budget: &mut BudgetTracker,
) -> usize {
    if !pool
        .facts
        .iter()
        .any(|f| matches!(f.term, CanonicalTerm::Forall(_, _)))
    {
        return 0;
    }

    let fact_snapshot: Vec<CanonicalTerm<G>> = pool.facts.iter().map(|f| f.term.clone()).collect();
    let targets = Targets::new(sub_ctx, goal_term, &fact_snapshot);
    let mut pending_insts: Vec<(usize, Vec<CanonicalTerm<G>>, CanonicalTerm<G>)> = Vec::new();

    for (fid, term) in fact_snapshot.iter().enumerate() {
        if pending_insts.len() >= MAX_INSTS_PER_WAVE {
            break;
        }
        if !matches!(term, CanonicalTerm::Forall(_, _)) {
            continue;
        }

        if !budget.consume_work(1) {
            break;
        }
        let (binder_tys, body) = strip_foralls(term);
        let k = binder_tys.len();
        if k == 0 || k > MAX_BINDERS {
            continue;
        }
        let mut try_emit = |slots: &[Option<CanonicalTerm<G>>]| {
            if pending_insts.len() >= MAX_INSTS_PER_WAVE {
                return;
            }
            if slots.iter().all(|s| s.is_some()) {
                let args: Vec<CanonicalTerm<G>> =
                    slots.iter().map(|s| s.clone().unwrap()).collect();
                // Verify each arg type-checks against its corresponding binder type in `sub_ctx`.
                if args.iter().zip(binder_tys.iter()).all(|(a, expected_ty)| {
                    sub_ctx
                        .scoped_term(a)
                        .is_ok_and(|sc| sc.core_type() == expected_ty)
                }) {
                    let inst = instantiate_many(body, &args);
                    if pool.find(&inst).is_none() {
                        pending_insts.push((fid, args, inst));
                    }
                }
            }
        };

        if !targets.apply(body, &binder_tys, budget, &mut try_emit) {
            return 0;
        }
        // 3. Small-domain direct instantiation for 1-variable local universal hypotheses
        if k == 1
            && binder_tys[0] == CoreType::Set
            && matches!(pool.facts[fid].origin, FactOrigin::Hyp(_))
            && targets.sets.len() <= 10
        {
            for gt in &targets.sets {
                let slots = [Some(gt.clone())];
                try_emit(&slots);
            }
        }
    }

    let mut added = 0;
    for (fid, args, inst) in pending_insts {
        if pool.find(&inst).is_none()
            && pool
                .insert(inst, FactOrigin::ForallElim(fid, args))
                .is_some()
        {
            added += 1;
        }
    }
    added
}
