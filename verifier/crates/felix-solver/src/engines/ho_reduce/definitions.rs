use super::*;

// ---------------------------------------------------------------------------
// Phase 3: Equational lambda / HO definition extraction & unfolding
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub(super) struct EqDef<G> {
    pub(super) source: FactRef,
    pub(super) binder_types: Vec<CoreType>,
    /// Ordered outer quantifier/guard prefix (`Forall` and interleaved `Imp` guards, e.g.
    /// monomorphized HOL4/Coq/Isabelle `∀x. g_s1(x) => (P x <=> ...)`).
    pub(super) steps: Vec<InterleavedStep>,
    pub(super) flipped: bool,
    pub(super) head: CanonicalTerm<G>,
    /// Maps each spine arg `0..def_arg_order.len()` on the LHS to its binder slot `0..binder_types.len()`.
    pub(super) def_arg_order: Vec<usize>,
    pub(super) lam_arity: usize,
    pub(super) rhs_has_ho_quantifier: bool,
}

impl<G> EqDef<G> {
    #[inline]
    pub(super) fn is_guarded(&self) -> bool {
        self.steps.iter().any(|s| matches!(s, InterleavedStep::Imp))
    }
}

pub(super) fn rhs_has_ho_structure<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    binder_types: &[CoreType],
    rhs: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> bool {
    if term_has_ho_syntactic(rhs) {
        return true;
    }
    // Check if `rhs` contains any subterm with a function (`Arrow`) or `Prop` argument type
    // using a lightweight hypothesis-free typing context (never weakens/clones `ctx.hypotheses()`).
    let mut ext = ProofContext::scoped(
        ctx.foundation().clone(),
        ctx.global_typing().clone(),
        ctx.types().clone(),
        Vec::new(),
    );
    for ty in binder_types {
        ext = ext.extend_binder(ty.clone());
    }
    let mut stack = vec![rhs];
    let mut seen = std::collections::HashSet::new();
    let mut visited = 0usize;
    while let Some(t) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(t)) {
            continue;
        }
        visited += 1;
        if visited > 1024 || !budget.prepay(1, credit) {
            return false;
        }
        match t {
            CanonicalTerm::App(f, a) => {
                if let Some(ty) = infer_core_type_fast(&ext, a) {
                    if matches!(ty, CoreType::Arrow(_, _) | CoreType::Prop) {
                        return true;
                    }
                }
                stack.push(f);
                stack.push(a);
            }
            CanonicalTerm::Not(a) => stack.push(a),
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::Eq(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            _ => {}
        }
    }
    false
}

pub(super) fn try_extract_eq_def<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: FactRef,
    formula: &CanonicalTerm<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Option<EqDef<G>> {
    extract_linked(ctx, source, formula, &[], budget, credit)
}

/// Extract an orientable acyclic first-order equational definition
/// `∀x_1..x_m:Set. f @ x_1 ... @ x_m = rhs` (`1 <= m <= 4`, `f` a `Global` absent from `rhs`,
/// compact quantifier-free `rhs`), used strictly inside `unfold_inside_lambdas` where first-order
/// superposition cannot rewrite under `Lam` binders (e.g., `λx. sub(f x, g x)` -> `λx. add(f x, neg(g x))`).
pub(super) fn try_extract_fo_eq_def<G: Clone + Ord>(
    source: FactRef,
    formula: &CanonicalTerm<G>,
) -> Option<EqDef<G>> {
    let mut binder_types = Vec::new();
    let mut cur = formula;
    while let CanonicalTerm::Forall(ty, body) = cur {
        if *ty != CoreType::Set || binder_types.len() >= 4 {
            return None;
        }
        binder_types.push(ty.clone());
        cur = body.as_ref();
    }
    let m = binder_types.len();
    if m == 0 {
        return None;
    }
    let CanonicalTerm::Eq(CoreType::Set, l, r) = cur else {
        return None;
    };
    for (lhs, rhs, flipped) in [(l.as_ref(), r.as_ref(), false), (r.as_ref(), l.as_ref(), true)] {
        let (raw_head, raw_args) = lhs.application_spine();
        if !matches!(raw_head, CanonicalTerm::Global(_)) || raw_args.len() != m {
            continue;
        }
        let mut seen = vec![false; m];
        let mut def_arg_order = Vec::with_capacity(m);
        let mut args_ok = true;
        for a in raw_args {
            if let CanonicalTerm::Bound(idx) = a {
                if *idx < m {
                    let slot = m - 1 - *idx;
                    if !seen[slot] {
                        seen[slot] = true;
                        def_arg_order.push(slot);
                        continue;
                    }
                }
            }
            args_ok = false;
            break;
        }
        if !args_ok || term_size_bounded(rhs, 32) > 32 {
            continue;
        }
        let rhs_is_simple = !crate::dag::any([rhs], |n| {
            matches!(
                n,
                CanonicalTerm::Forall(..) | CanonicalTerm::Exists(..) | CanonicalTerm::Lam(..)
            )
        });
        if !rhs_is_simple {
            continue;
        }
        if contains_term(rhs, raw_head, 0) {
            continue;
        }
        let steps = binder_types
            .iter()
            .cloned()
            .map(InterleavedStep::Forall)
            .collect();
        return Some(EqDef {
            source,
            binder_types,
            steps,
            flipped,
            head: raw_head.clone(),
            def_arg_order,
            lam_arity: 0,
            rhs_has_ho_quantifier: false,
        });
    }
    None
}

/// Unwrap 0..=2 η-expansion layers (`λx. Bound(idx + 1) @ x`,
/// `λx y. Bound(idx + 2) @ x @ y`) around a bare `Bound(idx)` so binder-encoded HO
/// definitions (e.g. Metamath `adf_ral_ax` / `adf_rex_ax` / `adf_reu_ax`) extract cleanly.
fn unwrap_eta_bound<G>(mut t: &CanonicalTerm<G>) -> Option<usize> {
    let mut k = 0usize;
    while let CanonicalTerm::Lam(_, body) = t {
        if k >= 2 {
            return None;
        }
        k += 1;
        t = body.as_ref();
    }
    let (head, args) = t.application_spine();
    if args.len() != k {
        return None;
    }
    for (pos, arg) in args.iter().enumerate() {
        if !matches!(arg, CanonicalTerm::Bound(bi) if *bi == k - 1 - pos) {
            return None;
        }
    }
    let CanonicalTerm::Bound(idx) = head else {
        return None;
    };
    idx.checked_sub(k)
}

/// A first-order abbreviation can expose a higher-order definition.
/// Restrict this exception to the goal-directed pass. Broad saturation
/// should not unfold arbitrary first-order equations in every hypothesis.
pub(super) fn extract_linked<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    source: FactRef,
    formula: &CanonicalTerm<G>,
    known: &[EqDef<G>],
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Option<EqDef<G>> {
    let mut binder_types = Vec::new();
    let mut steps = Vec::new();
    let mut imp_count = 0usize;
    let mut cur = formula;
    while steps.len() < 16 {
        match cur {
            CanonicalTerm::Forall(ty, body) if binder_types.len() < 8 => {
                binder_types.push(ty.clone());
                steps.push(InterleavedStep::Forall(ty.clone()));
                cur = body.as_ref();
            }
            CanonicalTerm::Imp(_, body) if imp_count < 8 => {
                imp_count += 1;
                steps.push(InterleavedStep::Imp);
                cur = body.as_ref();
            }
            _ => break,
        }
    }
    let CanonicalTerm::Eq(eq_ty, l, r) = cur else {
        return None;
    };
    let has_guards = imp_count > 0;
    let m = binder_types.len();
    if has_guards && m == 0 {
        return None;
    }

    for (lhs, rhs, flipped) in [
        (l.as_ref(), r.as_ref(), false),
        (r.as_ref(), l.as_ref(), true),
    ] {
        let (raw_head, raw_args) = lhs.application_spine();
        // Head must be a Global, Intrinsic, or ambient Bound (`>= m`), NOT a bound var or App/Lam.
        let base_head = match raw_head {
            CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_) => raw_head.clone(),
            CanonicalTerm::Bound(idx) if *idx >= m => CanonicalTerm::Bound(*idx - m),
            _ => continue,
        };
        // Allow leading closed `Prop` constant arguments (`Truth` / `Falsum`) on LHS before the
        // `m` distinct bound vars (e.g. `∀X1 X2:Set. ite @ ⊤ @ X1 @ X2 = X1`), forming a compound
        // `head_in_ctx = ite @ ⊤` so FOOL `ite` reduces immediately in Step 2.1!
        let mut fixed_prefix = 0usize;
        while fixed_prefix < raw_args.len()
            && matches!(
                raw_args[fixed_prefix],
                CanonicalTerm::Truth | CanonicalTerm::Falsum
            )
        {
            fixed_prefix += 1;
        }
        if fixed_prefix == 0 && !raw_args.is_empty() {
            if let CanonicalTerm::Eq(_, el, er) = raw_args[0] {
                if el == er && !has_free_bound(el, 0) {
                    fixed_prefix = 1;
                }
            }
        }
        if raw_args.len() != fixed_prefix + m {
            continue;
        }
        let mut head_in_ctx = base_head;
        for &fa in &raw_args[..fixed_prefix] {
            head_in_ctx = CanonicalTerm::App(Arc::new(head_in_ctx), Arc::new(fa.clone()));
        }
        // Check that trailing `m` args are a permutation of all `m` outer `Forall` binders `0..m`
        // (allowing 0..=2 η-expansion layers `λx. F @ x` around a binder variable).
        let mut seen = vec![false; m];
        let mut def_arg_order = Vec::with_capacity(m);
        let mut args_ok = true;
        for a in &raw_args[fixed_prefix..] {
            if let Some(idx) = unwrap_eta_bound(a) {
                if idx < m {
                    let slot = m - 1 - idx;
                    if !seen[slot] {
                        seen[slot] = true;
                        def_arg_order.push(slot);
                        continue;
                    }
                }
            }
            args_ok = false;
            break;
        }
        if !args_ok {
            continue;
        }
        // Count outer `Lam`s on RHS.
        let mut lam_arity = 0usize;
        let mut inner_rhs = rhs;
        while let CanonicalTerm::Lam(_, b) = inner_rhs {
            lam_arity += 1;
            inner_rhs = b.as_ref();
        }
        if has_guards && fixed_prefix > 0 {
            continue;
        }
        // Only unfold definitions with lambda RHS, HO/Prop-arg structure in RHS (`ite`,
        // Knaster-Tarski/quantified HO predicates), `Prop`-constant specialized LHS
        // (`ite @ ⊤ @ X1 @ X2 = X1`), OR Arrow-typed alias equations (`c = f @ a`).
        // Guarded definitions strictly require genuine HO/lambda/arrow structure on RHS
        // so first-order guarded equivalences stay in `superposition` without exploding.
        let is_arrow_alias = matches!(eq_ty, CoreType::Arrow(_, _))
            && matches!(
                rhs,
                CanonicalTerm::App(_, _) | CanonicalTerm::Global(_) | CanonicalTerm::Bound(_)
            );
        let has_ho_rhs = lam_arity > 0
            || is_arrow_alias
            || rhs_has_ho_structure(ctx, &binder_types, rhs, budget, credit);
        if has_guards {
            if !has_ho_rhs {
                continue;
            }
        } else if fixed_prefix == 0
            && !has_ho_rhs
            && !known
                .iter()
                .any(|def| &def.head == rhs.application_spine().0)
        {
            continue;
        }
        // Guard against self-recursive definitions (`head` appearing in `rhs`).
        let shifted_head = if m == 0 {
            head_in_ctx.clone()
        } else {
            felix_core::shift_canonical(m, 0, &head_in_ctx)
        };
        if contains_term(rhs, &shifted_head, 0) {
            continue;
        }
        return Some(EqDef {
            source,
            binder_types,
            steps,
            flipped,
            head: head_in_ctx,
            def_arg_order,
            lam_arity,
            rhs_has_ho_quantifier: has_ho_quantifier(inner_rhs),
        });
    }
    None
}

/// Extract the distinct closed head symbols (`Global`, `Intrinsic`, or unshifted ambient `Bound`)
/// referenced on the RHS of an extracted `EqDef`, so mutual-recursion cycles (`A -> B -> A`,
/// e.g. Metamath `ccsn(A) = ccpr(A, A)` + `ccpr(A, B) = ccun(ccsn(A), ccsn(B))`) can be broken
/// cleanly before unfolding.
fn collect_def_rhs_heads<'a, G: Clone + Ord + 'a>(
    ctx: &'a ProofContext<G>,
    premise_at: &impl Fn(usize) -> Option<&'a CanonicalTerm<G>>,
    def: &EqDef<G>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Option<BTreeSet<CanonicalTerm<G>>> {
    let mut out = BTreeSet::new();
    let formula = match def.source {
        FactRef::Premise(ix) => premise_at(ix)?,
        FactRef::HypFromBottom(bix) => {
            let len = ctx.hypotheses().len();
            if bix >= len {
                return None;
            }
            ctx.hypotheses()[len - 1 - bix].term()
        }
    };
    let mut cur = formula;
    let m = def.binder_types.len();
    for step in &def.steps {
        cur = match (step, cur) {
            (InterleavedStep::Forall(_), CanonicalTerm::Forall(_, b)) => b.as_ref(),
            (InterleavedStep::Imp, CanonicalTerm::Imp(_, b)) => b.as_ref(),
            _ => return None,
        };
    }
    let CanonicalTerm::Eq(_, l, r) = cur else {
        return None;
    };
    let rhs = if def.flipped { l.as_ref() } else { r.as_ref() };
    let mut stack: Vec<(&CanonicalTerm<G>, usize)> = vec![(rhs, m)];
    let mut seen: std::collections::HashSet<(*const CanonicalTerm<G>, usize)> =
        std::collections::HashSet::new();
    let mut steps = 0usize;
    while let Some((t, d)) = stack.pop() {
        if !seen.insert((std::ptr::from_ref(t), d)) {
            continue;
        }
        steps += 1;
        if steps > 512 || !budget.prepay(1, credit) {
            return None;
        }
        match t {
            CanonicalTerm::Global(_) | CanonicalTerm::Intrinsic(_) => {
                out.insert(t.clone());
            }
            CanonicalTerm::Bound(i) if *i >= d => {
                out.insert(CanonicalTerm::Bound(*i - d));
            }
            CanonicalTerm::App(f, a)
            | CanonicalTerm::And(f, a)
            | CanonicalTerm::Or(f, a)
            | CanonicalTerm::Imp(f, a)
            | CanonicalTerm::Eq(_, f, a) => {
                stack.push((f, d));
                stack.push((a, d));
            }
            CanonicalTerm::Not(a) => stack.push((a, d)),
            CanonicalTerm::Lam(_, b)
            | CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b) => {
                stack.push((b, d + 1));
            }
            _ => {}
        }
    }
    Some(out)
}

/// Filter `defs` to an acyclic, conflict-free unfolding set (prioritizing genuine λ-definitions,
/// `Prop`-specialized rules, lower arity, and closer SInE distance). Any mutually recursive
/// algebraic cycle (`ccsn <-> ccpr`) or truncated/unbudgeted RHS is broken here and left to
/// `superposition`'s well-founded KBO/LPO rewriting!
pub(super) fn filter_acyclic_defs<'a, G: Clone + Ord + 'a>(
    ctx: &'a ProofContext<G>,
    premise_at: impl Fn(usize) -> Option<&'a CanonicalTerm<G>>,
    prem_levels: &[u8],
    defs: &mut Vec<EqDef<G>>,
    budget: &mut BudgetTracker,
) {
    filter_acyclic_defs_with_base(ctx, premise_at, prem_levels, &[], defs, budget);
}

/// Filter `defs` to an acyclic, conflict-free unfolding set compatible with an already-accepted
/// `base_defs` dependency graph (preventing cross-set cycles between `round.defs` and `fo_defs`).
pub(super) fn filter_acyclic_defs_with_base<'a, G: Clone + Ord + 'a>(
    ctx: &'a ProofContext<G>,
    premise_at: impl Fn(usize) -> Option<&'a CanonicalTerm<G>>,
    prem_levels: &[u8],
    base_defs: &[EqDef<G>],
    defs: &mut Vec<EqDef<G>>,
    budget: &mut BudgetTracker,
) {
    if defs.is_empty() {
        return;
    }
    defs.sort_by_key(|d| {
        (
            d.is_guarded(),
            matches!(d.source, FactRef::Premise(_)),
            d.lam_arity == 0,
            !matches!(d.head, CanonicalTerm::App(_, _)),
            d.binder_types.len(),
            fact_sine_level(d.source, prem_levels),
        )
    });
    let mut kept: Vec<EqDef<G>> = Vec::with_capacity(defs.len());
    // Track `(has_unguarded, guarded_count)` per exact head: keep at most 1 unguarded def
    // (blocking guarded defs for the same head), while allowing up to 3 distinct multi-case
    // guarded defs for the same head (each still checked for acyclicity against `adj`).
    let mut head_counts: BTreeMap<CanonicalTerm<G>, (bool, usize)> = BTreeMap::new();
    let mut adj: BTreeMap<CanonicalTerm<G>, BTreeSet<CanonicalTerm<G>>> = BTreeMap::new();
    let mut credit = 0usize;
    for bdef in base_defs {
        if !budget.prepay(1, &mut credit) {
            defs.clear();
            return;
        }
        let entry = head_counts.entry(bdef.head.clone()).or_insert((false, 0));
        if bdef.is_guarded() {
            entry.1 = entry.1.saturating_add(1);
        } else {
            entry.0 = true;
        }
        let base_head = bdef.head.application_spine().0.clone();
        if let Some(rhs_heads) =
            collect_def_rhs_heads(ctx, &premise_at, bdef, budget, &mut credit)
        {
            adj.entry(base_head).or_default().extend(rhs_heads);
        }
    }

    for def in defs.drain(..) {
        if !budget.prepay(1, &mut credit) {
            break;
        }
        // Keep at most 1 unguarded def per exact head (`ite @ ⊤` and `ite @ ⊥` are distinct),
        // or up to 3 multi-case guarded defs when no unguarded def exists for that head.
        let (has_unguarded, guarded_cnt) = head_counts.get(&def.head).copied().unwrap_or((false, 0));
        if has_unguarded || (def.is_guarded() && guarded_cnt >= 3) {
            continue;
        }
        let base_head = def.head.application_spine().0.clone();
        let Some(rhs_heads) =
            collect_def_rhs_heads(ctx, &premise_at, &def, budget, &mut credit)
        else {
            continue;
        };
        // Check if `base_head` is reachable from any `h ∈ rhs_heads` in `adj` (mutual cycle!).
        let mut creates_cycle = rhs_heads.contains(&base_head);
        if !creates_cycle && !adj.is_empty() {
            let mut visited: BTreeSet<&CanonicalTerm<G>> = BTreeSet::new();
            let mut stack: Vec<&CanonicalTerm<G>> = rhs_heads.iter().collect();
            while let Some(cur) = stack.pop() {
                if !visited.insert(cur) {
                    continue;
                }
                if cur == &base_head {
                    creates_cycle = true;
                    break;
                }
                if let Some(nbrs) = adj.get(cur) {
                    if !budget.prepay(nbrs.len().max(1), &mut credit) {
                        creates_cycle = true;
                        break;
                    }
                    for n in nbrs {
                        if !visited.contains(n) {
                            stack.push(n);
                        }
                    }
                } else if !budget.prepay(1, &mut credit) {
                    creates_cycle = true;
                    break;
                }
            }
        }
        if creates_cycle {
            continue;
        }
        let entry = head_counts.entry(def.head.clone()).or_insert((false, 0));
        if def.is_guarded() {
            entry.1 = entry.1.saturating_add(1);
        } else {
            entry.0 = true;
        }
        adj.entry(base_head).or_default().extend(rhs_heads);
        kept.push(def);
    }
    *defs = kept;
}

/// Collect closed occurrences of `def.head @ a_0 ... @ a_{total-1}` inside `term`.
/// When `allow_unapplied_zero_binder` is `true` and `def.def_arg_order.is_empty()`
/// (a 0-binder λ definition `c = λ...`), also collect bare `def.head` so partially applied
/// or unapplied combinators/Church numerals in the goal unfold and β-normalize!
pub(super) fn collect_def_occurrences<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
    def: &EqDef<G>,
    depth: usize,
    allow_unapplied_zero_binder: bool,
    out: &mut BTreeSet<CanonicalTerm<G>>,
    budget: &mut BudgetTracker,
    credit: &mut usize,
) -> Option<()> {
    let arity = def.def_arg_order.len().checked_add(def.lam_arity)?;
    let allow_bare = arity == 0 || (allow_unapplied_zero_binder && def.def_arg_order.is_empty());
    let mut heads = BTreeMap::new();
    crate::dag::scoped(term, depth, |node, d| {
        budget.prepay(1, credit).then_some(())?;
        let head = if d == 0 {
            &def.head
        } else {
            heads
                .entry(d)
                .or_insert_with(|| felix_core::shift_canonical(d, 0, &def.head))
        };
        if allow_bare && node == head {
            out.insert(def.head.clone());
        }
        // Every over-applied occurrence has its saturated prefix as a
        // descendant. Match that node directly and keep its shared edges.
        if arity > 0 {
            let mut prefix = node;
            for _ in 0..arity {
                let CanonicalTerm::App(f, _) = prefix else {
                    return Some(());
                };
                budget.prepay(1, credit).then_some(())?;
                prefix = f;
            }
            if prefix == head {
                if let Some(closed) = unshift_canonical(node, d, 0) {
                    out.insert(closed);
                }
            }
        }
        Some(())
    })
}

/// Build the kernel proof `(def.head @ a_0 ... @ a_{k-1}) = rhs_beta_norm` in `ctx`
/// for an unguarded `EqDef`.
pub(super) fn prove_unfold_eq<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    def: &EqDef<G>,
    occ: &CanonicalTerm<G>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
) -> Result<(BuiltProof<G>, CanonicalTerm<G>), ReconstructError> {
    let mut credit = 0usize;
    prove_unfold_eq_with_guards(ctx, def, occ, None, rec, budget, &mut credit)
}

/// Build the kernel proof `(def.head @ a_0 ... @ a_{k-1}) = rhs_beta_norm` in `ctx`,
/// discharging any interleaved `Imp` guards (e.g. monomorphized `g_s1(x) => ...`) via
/// `guarded::prove_guard_formula` when `guard_index` is provided (100% 0-TCB).
pub(super) fn prove_unfold_eq_with_guards<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    def: &EqDef<G>,
    occ: &CanonicalTerm<G>,
    guard_index: Option<&guarded::GuardIndex<G>>,
    rec: &mut ProofReconstructor<'_, G>,
    budget: &mut BudgetTracker,
    guard_credit: &mut usize,
) -> Result<(BuiltProof<G>, CanonicalTerm<G>), ReconstructError> {
    if def.is_guarded() && guard_index.is_none() {
        return Err(ReconstructError::CoreCheck);
    }
    let (_head, all_args) = occ.application_spine();
    let (_, fixed_args) = def.head.application_spine();
    let fixed_len = fixed_args.len();
    let m = def.binder_types.len();
    let total = m + def.lam_arity;
    let is_bare_zero_binder = fixed_len == 0 && m == 0 && all_args.is_empty();
    if !is_bare_zero_binder && all_args.len() != fixed_len + total {
        return Err(ReconstructError::CoreCheck);
    }
    let args = if is_bare_zero_binder {
        &all_args[..]
    } else {
        &all_args[fixed_len..]
    };

    let mut pf = materialize_fact(def.source, ctx, rec)?;
    // Instantiate outer `Forall` binders `0..m` and discharge any interleaved `Imp` guards.
    if !def.steps.is_empty() {
        let mut slot_args: Vec<Option<&CanonicalTerm<G>>> = vec![None; m];
        for (arg_pos, &slot) in def.def_arg_order.iter().enumerate() {
            slot_args[slot] = Some(args[arg_pos]);
        }
        let mut slot_idx = 0usize;
        for step in &def.steps {
            match step {
                InterleavedStep::Forall(expected_ty) => {
                    let a = slot_args
                        .get(slot_idx)
                        .and_then(|o| *o)
                        .ok_or(ReconstructError::CoreCheck)?;
                    slot_idx += 1;
                    let a_sc = ctx
                        .scoped_term(a)
                        .map_err(|_| ReconstructError::CoreCheck)?;
                    if a_sc.core_type() != expected_ty {
                        return Err(ReconstructError::CoreCheck);
                    }
                    pf = rec.prove_forall_elim(pf, a_sc)?;
                }
                InterleavedStep::Imp => {
                    let Some(gidx) = guard_index else {
                        return Err(ReconstructError::CoreCheck);
                    };
                    let CanonicalTerm::Imp(ant, _) = pf.statement().term() else {
                        return Err(ReconstructError::CoreCheck);
                    };
                    let raw_ant = ant.as_ref().clone();
                    let ant_t =
                        beta_norm_checked(&raw_ant, budget).unwrap_or_else(|| raw_ant.clone());
                    let Some(mut guard_pf) = guarded::prove_guard_formula(
                        ctx,
                        &ant_t,
                        0,
                        gidx,
                        2,
                        budget,
                        guard_credit,
                        rec,
                    )?
                    else {
                        return Err(ReconstructError::CoreCheck);
                    };
                    if ant_t != raw_ant {
                        let raw_sc = ctx
                            .scoped_term(&raw_ant)
                            .map_err(|_| ReconstructError::CoreCheck)?;
                        guard_pf = rec.prove_convert_in(ctx, guard_pf, &raw_sc)?;
                    }
                    pf = rec.prove_imp_elim(pf, guard_pf)?;
                }
            }
        }
    }
    if def.flipped {
        pf = rec.prove_symm_in(ctx, pf)?;
    }

    // Apply `lam_arity` extra arguments via `prove_cong_app` (skipped for bare 0-binder `c = λ...`).
    if !is_bare_zero_binder {
        for a in &args[m..total] {
            let a_sc = ctx
                .scoped_term(a)
                .map_err(|_| ReconstructError::CoreCheck)?;
            let a_refl = rec.prove_refl(&a_sc)?;
            pf = rec.prove_cong_app(pf, a_refl)?;
        }
    }

    // β-normalize the RHS (and verify/β-normalize any η-expanded LHS back to `occ`, rejecting
    // non-β-convertible instantiations or exponential Church β-blowups cleanly with 0 rejections).
    let (eq_ty, eq_lhs, eq_rhs) = match pf.statement().term() {
        CanonicalTerm::Eq(ty, l, r) => (ty.clone(), l.as_ref().clone(), r.as_ref().clone()),
        _ => return Err(ReconstructError::CoreCheck),
    };
    let target_lhs = if eq_lhs == *occ {
        eq_lhs.clone()
    } else if let (Some(lhs_n), Some(occ_n)) = (
        beta_norm_checked(&eq_lhs, budget),
        beta_norm_checked(occ, budget),
    ) {
        if lhs_n == occ_n {
            occ.clone()
        } else {
            return Err(ReconstructError::CoreCheck);
        }
    } else {
        return Err(ReconstructError::CoreCheck);
    };
    let rhs_norm = beta_norm_checked(&eq_rhs, budget).ok_or(ReconstructError::CoreCheck)?;
    if target_lhs != eq_lhs || rhs_norm != eq_rhs {
        let target_eq = CanonicalTerm::Eq(eq_ty, Arc::new(target_lhs), Arc::new(rhs_norm.clone()));
        let target_sc = ctx
            .scoped_term(&target_eq)
            .map_err(|_| ReconstructError::CoreCheck)?;
        pf = rec.prove_convert_in(ctx, pf, &target_sc)?;
    }
    Ok((pf, rhs_norm))
}
