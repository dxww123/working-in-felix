//! Bounded relevance keys for selecting hypotheses and definition views.
use super::evidence::split_hyp_leaves_shallow;
use super::*;

/// Compact zero-`HashSet`-per-hypothesis goal relevance keys (up to 32 globals + 32 free binders).
#[derive(Clone)]
pub(super) struct RelevanceKeys {
    globals: Vec<GlobalId>,
    bounds: Vec<usize>,
}

fn is_flat_first_order_term(root: &CanonicalTerm<GlobalId>) -> bool {
    let mut stack = vec![root];
    let mut visited = 0usize;
    while let Some(cur) = stack.pop() {
        visited += 1;
        if visited > 64 {
            return false;
        }
        match cur {
            CanonicalTerm::Lam(_, _)
            | CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _)
            | CanonicalTerm::LogicalSelect(_) => return false,
            CanonicalTerm::Intrinsic(
                felix_core::CoreIntrinsicTag::Sep
                | felix_core::CoreIntrinsicTag::Repl
                | felix_core::CoreIntrinsicTag::ISetLfp,
            ) => return false,
            CanonicalTerm::App(f, a)
            | CanonicalTerm::And(f, a)
            | CanonicalTerm::Or(f, a)
            | CanonicalTerm::Imp(f, a)
            | CanonicalTerm::Eq(_, f, a) => {
                stack.push(a.as_ref());
                stack.push(f.as_ref());
            }
            CanonicalTerm::Not(p) => stack.push(p.as_ref()),
            CanonicalTerm::Global(_)
            | CanonicalTerm::Bound(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Truth
            | CanonicalTerm::Falsum => {}
        }
    }
    true
}

fn collect_flat_subterms<'a>(
    root: &'a CanonicalTerm<GlobalId>,
    out: &mut Vec<&'a CanonicalTerm<GlobalId>>,
) {
    let mut stack = vec![root];
    let mut visited = 0usize;
    while let Some(cur) = stack.pop() {
        visited += 1;
        if visited > 96 || out.len() >= 32 {
            break;
        }
        match cur {
            CanonicalTerm::Bound(_) | CanonicalTerm::Global(_) => {
                if !out.contains(&cur) {
                    out.push(cur);
                }
            }
            CanonicalTerm::App(f, a) => {
                if is_flat_first_order_term(cur) && !out.contains(&cur) {
                    out.push(cur);
                }
                stack.push(a.as_ref());
                stack.push(f.as_ref());
            }
            CanonicalTerm::And(f, a)
            | CanonicalTerm::Or(f, a)
            | CanonicalTerm::Imp(f, a)
            | CanonicalTerm::Eq(_, f, a) => {
                stack.push(a.as_ref());
                stack.push(f.as_ref());
            }
            CanonicalTerm::Not(p) => stack.push(p.as_ref()),
            CanonicalTerm::Forall(_, _)
            | CanonicalTerm::Exists(_, _)
            | CanonicalTerm::Lam(_, _)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Truth
            | CanonicalTerm::Falsum => {}
        }
    }
}

impl RelevanceKeys {
    pub(super) fn from_term(root: &CanonicalTerm<GlobalId>) -> Self {
        let mut keys = Self {
            globals: Vec::new(),
            bounds: Vec::new(),
        };
        keys.extend_from_term(root);
        keys
    }

    pub(super) fn extend_from_term(&mut self, root: &CanonicalTerm<GlobalId>) {
        let mut stack = vec![(root, 0usize)];
        let mut visited = 0usize;
        while let Some((cur, d)) = stack.pop() {
            visited += 1;
            if visited > 192 || (self.globals.len() >= 32 && self.bounds.len() >= 32) {
                break;
            }
            match cur {
                CanonicalTerm::Global(g) => {
                    if self.globals.len() < 32 && !self.globals.contains(g) {
                        self.globals.push(*g);
                    }
                }
                CanonicalTerm::Bound(ix) => {
                    if *ix >= d {
                        let b = *ix - d;
                        if self.bounds.len() < 32 && !self.bounds.contains(&b) {
                            self.bounds.push(b);
                        }
                    }
                }
                CanonicalTerm::App(f, a)
                | CanonicalTerm::And(f, a)
                | CanonicalTerm::Or(f, a)
                | CanonicalTerm::Imp(f, a)
                | CanonicalTerm::Eq(_, f, a) => {
                    stack.push((a.as_ref(), d));
                    stack.push((f.as_ref(), d));
                }
                CanonicalTerm::Not(p) => stack.push((p.as_ref(), d)),
                CanonicalTerm::Forall(_, b)
                | CanonicalTerm::Exists(_, b)
                | CanonicalTerm::Lam(_, b) => {
                    stack.push((b.as_ref(), d + 1));
                }
                CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::LogicalSelect(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::Falsum
                | CanonicalTerm::Truth => {}
            }
        }
    }

    /// Close `self` by up to two non-cascading exact congruence hops across ground binder-free
    /// `Set` equality hypotheses `l = r` whose LHS or RHS literally equals a subterm in the
    /// frontier snapshot (skipping `Lam`/`Sep`/`Repl`/`Forall`/`Exists` comprehensions and
    /// deferring frontier insertion until each pass completes so reverse-ordered `ctx.hypotheses()`
    /// cannot cascade arbitrarily far, e.g. `T -> S_f -> z -> R` in 3 hops).
    pub(super) fn close_under_exact_equalities(
        &mut self,
        ctx: &ProofContext<GlobalId>,
        seed_root: &CanonicalTerm<GlobalId>,
    ) {
        let mut subterms: Vec<&CanonicalTerm<GlobalId>> = Vec::new();
        collect_flat_subterms(seed_root, &mut subterms);
        if subterms.is_empty() {
            return;
        }
        for _ in 0..2 {
            let mut next_added: Vec<&CanonicalTerm<GlobalId>> = Vec::new();
            for hyp in ctx.hypotheses() {
                for leaf in split_hyp_leaves_shallow(hyp.term(), 16) {
                    if let CanonicalTerm::Eq(CoreType::Set, l, r) = leaf {
                        let lr = l.as_ref();
                        let rr = r.as_ref();
                        let l_hit = subterms.contains(&lr);
                        let r_hit = subterms.contains(&rr);
                        if (l_hit ^ r_hit)
                            && is_flat_first_order_term(lr)
                            && is_flat_first_order_term(rr)
                        {
                            let other = if l_hit { rr } else { lr };
                            self.extend_from_term(other);
                            if subterms.len() + next_added.len() < 32 {
                                collect_flat_subterms(other, &mut next_added);
                            }
                        }
                    }
                }
            }
            let before = subterms.len();
            for t in next_added {
                if subterms.len() >= 32 {
                    break;
                }
                if !subterms.contains(&t) {
                    subterms.push(t);
                }
            }
            if subterms.len() == before || subterms.len() >= 32 {
                break;
            }
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.globals.is_empty() && self.bounds.is_empty()
    }

    /// Count distinct matching globals (`* 3`) and free binders (`* 2`) using two `u32` bitmasks
    /// (zero heap allocation for scoring!).
    pub(super) fn score(&self, term: &CanonicalTerm<GlobalId>) -> usize {
        if self.is_empty() {
            return 0;
        }
        let mut g_mask: u32 = 0;
        let mut b_mask: u32 = 0;
        let mut stack = vec![(term, 0usize)];
        let mut visited = 0usize;
        while let Some((cur, d)) = stack.pop() {
            visited += 1;
            if visited > 192 {
                break;
            }
            match cur {
                CanonicalTerm::Global(g) => {
                    if let Some(pos) = self.globals.iter().position(|x| x == g) {
                        g_mask |= 1u32 << pos;
                    }
                }
                CanonicalTerm::Bound(ix) => {
                    if *ix >= d {
                        let b = *ix - d;
                        if let Some(pos) = self.bounds.iter().position(|x| *x == b) {
                            b_mask |= 1u32 << pos;
                        }
                    }
                }
                CanonicalTerm::App(f, a)
                | CanonicalTerm::And(f, a)
                | CanonicalTerm::Or(f, a)
                | CanonicalTerm::Imp(f, a)
                | CanonicalTerm::Eq(_, f, a) => {
                    stack.push((a.as_ref(), d));
                    stack.push((f.as_ref(), d));
                }
                CanonicalTerm::Not(p) => stack.push((p.as_ref(), d)),
                CanonicalTerm::Forall(_, b)
                | CanonicalTerm::Exists(_, b)
                | CanonicalTerm::Lam(_, b) => {
                    stack.push((b.as_ref(), d + 1));
                }
                CanonicalTerm::Intrinsic(_)
                | CanonicalTerm::LogicalSelect(_)
                | CanonicalTerm::OpaqueInteger(_)
                | CanonicalTerm::Falsum
                | CanonicalTerm::Truth => {}
            }
        }
        (g_mask.count_ones() as usize) * 3 + (b_mask.count_ones() as usize) * 2
    }
}

/// Primary outer defined-symbol head for fair per-head round-robin ordering (`occ = 0` for the
/// most relevant instance of EVERY distinct predicate/membership head before any 2nd duplicate,
/// preventing 15 copies of `_ ∈ ℝ` or `surrealLt` from starving `metric_space(RealMetric)` or
/// `B ⊆ carrier[G]`!).
pub(super) fn primary_observation_head(term: &CanonicalTerm<GlobalId>) -> Option<GlobalId> {
    let obs = observe_proposition_roots(term);
    for o in obs {
        match o {
            RootObservation::Predicate {
                subject: CanonicalTerm::Global(g),
                ..
            }
            | RootObservation::Membership {
                set_subject: CanonicalTerm::Global(g),
                ..
            }
            | RootObservation::EqualityLeft {
                subject: CanonicalTerm::Global(g),
                ..
            }
            | RootObservation::EqualityRight {
                subject: CanonicalTerm::Global(g),
                ..
            } => return Some(g),
            _ => {}
        }
    }
    None
}

/// Cheap iterative check whether a formula has any positive `Eq` conclusion under `∀`/`→`/`∧`
/// (avoids compiling rules / collecting `ground_facts` when no cited theorem states an equality!).
pub(super) fn has_positive_eq_conclusion(root: &CanonicalTerm<GlobalId>) -> bool {
    let mut stack = vec![root];
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        steps += 1;
        if steps > 128 {
            return true;
        }
        match cur {
            CanonicalTerm::Eq(_, _, _) => return true,
            CanonicalTerm::Forall(_, b) => stack.push(b.as_ref()),
            CanonicalTerm::Imp(_, r) => stack.push(r.as_ref()),
            CanonicalTerm::And(l, r) => {
                stack.push(r.as_ref());
                stack.push(l.as_ref());
            }
            _ => {}
        }
    }
    false
}

/// Iterative check whether `root` mentions any free de Bruijn index `< limit`.
pub(super) fn mentions_bound_lt(root: &CanonicalTerm<GlobalId>, limit: usize) -> bool {
    if limit == 0 {
        return false;
    }
    let mut stack = vec![(root, 0usize)];
    let mut seen: Option<HashSet<(usize, usize)>> = None;
    let mut steps = 0usize;
    while let Some((cur, d)) = stack.pop() {
        steps += 1;
        if steps > 32
            && !seen
                .get_or_insert_with(HashSet::new)
                .insert((cur as *const CanonicalTerm<GlobalId> as usize, d))
        {
            continue;
        }
        match cur {
            CanonicalTerm::Bound(ix) => {
                if *ix >= d && (*ix - d) < limit {
                    return true;
                }
            }
            CanonicalTerm::App(f, a)
            | CanonicalTerm::And(f, a)
            | CanonicalTerm::Or(f, a)
            | CanonicalTerm::Imp(f, a)
            | CanonicalTerm::Eq(_, f, a) => {
                stack.push((a.as_ref(), d));
                stack.push((f.as_ref(), d));
            }
            CanonicalTerm::Not(p) => stack.push((p.as_ref(), d)),
            CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b)
            | CanonicalTerm::Lam(_, b) => {
                stack.push((b.as_ref(), d + 1));
            }
            CanonicalTerm::Global(_)
            | CanonicalTerm::Intrinsic(_)
            | CanonicalTerm::LogicalSelect(_)
            | CanonicalTerm::OpaqueInteger(_)
            | CanonicalTerm::Falsum
            | CanonicalTerm::Truth => {}
        }
    }
    false
}
