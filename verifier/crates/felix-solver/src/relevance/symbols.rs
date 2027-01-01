//! Symbol-triggered relevance shared by higher-order and instantiation passes.
//! Scan statements by reference and retain the original premise indices.
use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
use felix_kernel::ProofContext;
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Symbol<G> {
    Global(G),
    Ambient(usize),
    Intrinsic(CoreIntrinsicTag),
}

pub(crate) fn head<G: Clone>(term: &CanonicalTerm<G>) -> Option<Symbol<G>> {
    match term {
        CanonicalTerm::Global(g) => Some(Symbol::Global(g.clone())),
        CanonicalTerm::Bound(i) => Some(Symbol::Ambient(*i)),
        CanonicalTerm::Intrinsic(tag) if *tag != CoreIntrinsicTag::Empty => {
            Some(Symbol::Intrinsic(*tag))
        }
        _ => None,
    }
}

fn collect<G: Clone + Ord>(
    term: &CanonicalTerm<G>,
    out: &mut BTreeSet<Symbol<G>>,
    eq_types: Option<&mut BTreeSet<CoreType>>,
    visit: &mut impl FnMut() -> Option<()>,
) -> Option<()> {
    let mut eq_types = eq_types;
    crate::dag::scoped(term, 0, |cur, d| {
        visit()?;
        match cur {
            CanonicalTerm::Global(g) => {
                out.insert(Symbol::Global(g.clone()));
            }
            CanonicalTerm::Bound(i) if *i >= d => {
                out.insert(Symbol::Ambient(*i - d));
            }
            CanonicalTerm::Intrinsic(tag) if *tag != CoreIntrinsicTag::Empty => {
                out.insert(Symbol::Intrinsic(*tag));
            }
            CanonicalTerm::Eq(ty, _, _) if *ty != CoreType::Prop => {
                if let Some(et) = eq_types.as_deref_mut() {
                    et.insert(ty.clone());
                }
            }
            _ => {}
        }
        Some(())
    })
}

fn is_atomic_prop<G>(term: &CanonicalTerm<G>) -> bool {
    match term {
        CanonicalTerm::Eq(ty, ..) => *ty != felix_core::CoreType::Prop,
        CanonicalTerm::App(..)
        | CanonicalTerm::Global(_)
        | CanonicalTerm::Bound(_)
        | CanonicalTerm::Intrinsic(_)
        | CanonicalTerm::Truth => true,
        _ => false,
    }
}

fn is_pos_conj_of_atomics<G>(
    term: &CanonicalTerm<G>,
    seen: &mut std::collections::HashSet<*const CanonicalTerm<G>>,
    visit: &mut impl FnMut() -> Option<()>,
) -> Option<bool> {
    let mut stack = vec![term];
    while let Some(cur) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(cur)) {
            continue;
        }
        visit()?;
        match cur {
            CanonicalTerm::And(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            _ if is_atomic_prop(cur) => {}
            _ => return Some(false),
        }
    }
    Some(true)
}

fn is_all_negative_clause<G>(
    mut term: &CanonicalTerm<G>,
    visit: &mut impl FnMut() -> Option<()>,
) -> Option<bool> {
    while let CanonicalTerm::Forall(_, body) = term {
        visit()?;
        term = body;
    }
    let mut seen: std::collections::HashSet<*const CanonicalTerm<G>> =
        std::collections::HashSet::new();
    let mut conj_seen: std::collections::HashSet<*const CanonicalTerm<G>> =
        std::collections::HashSet::new();
    let mut stack = vec![term];
    let mut saw_lit = false;
    while let Some(cur) = stack.pop() {
        if !seen.insert(std::ptr::from_ref(cur)) {
            continue;
        }
        visit()?;
        match cur {
            CanonicalTerm::Or(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            CanonicalTerm::Imp(a, b) => {
                if !is_pos_conj_of_atomics(a, &mut conj_seen, visit)? {
                    return Some(false);
                }
                saw_lit = true;
                stack.push(b);
            }
            CanonicalTerm::Not(inner) => {
                if !is_pos_conj_of_atomics(inner, &mut conj_seen, visit)? {
                    return Some(false);
                }
                saw_lit = true;
            }
            CanonicalTerm::Falsum => {
                saw_lit = true;
            }
            _ => return Some(false),
        }
    }
    Some(saw_lit)
}

/// Detect formula-level extensionality axioms (`∀x y ... . R(x,y) => x = y` or `~R(x,y) | x = y`)
/// with `2..=4` outer quantifiers, a unique positive outer-variable equality `x = y` (non-`Prop`),
/// both `x` and `y` occurring outside it, and no other variable-variable equality (excluding
/// reflexivity, symmetry, and transitivity).
fn extensionality_eq_type<G>(
    term: &CanonicalTerm<G>,
    visit: &mut impl FnMut() -> Option<()>,
) -> Option<Option<CoreType>> {
    let mut binders = Vec::new();
    let mut body = term;
    while let CanonicalTerm::Forall(ty, inner) = body {
        visit()?;
        binders.push(ty);
        if binders.len() > 4 {
            return Some(None);
        }
        body = inner;
    }
    let m = binders.len();
    if m < 2 {
        return Some(None);
    }

    // Collect top-level positive disjuncts (via `Or` / RHS of `Imp`) to find a unique `Bound(x) = Bound(y)`.
    let mut pos_eq: Option<(*const CanonicalTerm<G>, usize, usize, CoreType)> = None;
    let mut stack = vec![body];
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        visit()?;
        steps += 1;
        if steps > 32 {
            return Some(None);
        }
        match cur {
            CanonicalTerm::Or(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            CanonicalTerm::Imp(_, b) => {
                stack.push(b);
            }
            CanonicalTerm::Eq(ty, l, r) if *ty != CoreType::Prop => {
                if let (CanonicalTerm::Bound(a), CanonicalTerm::Bound(b)) =
                    (l.as_ref(), r.as_ref())
                {
                    if *a != *b && *a < m && *b < m {
                        if pos_eq.is_some() {
                            return Some(None);
                        }
                        pos_eq = Some((std::ptr::from_ref(cur), *a, *b, ty.clone()));
                    }
                }
            }
            _ => {}
        }
    }
    let Some((eq_ptr, ix, iy, eq_ty)) = pos_eq else {
        return Some(None);
    };

    // Verify no other `Bound = Bound` appears anywhere in `body`, and both `ix` & `iy` occur outside `eq_ptr`.
    let mut other_var_eq = false;
    let mut seen_x = false;
    let mut seen_y = false;
    let mut nodes = 0usize;
    let mut scan_stack = vec![(body, 0usize)];
    let mut visited: std::collections::HashSet<(*const CanonicalTerm<G>, usize)> =
        std::collections::HashSet::new();
    while let Some((cur, d)) = scan_stack.pop() {
        if std::ptr::from_ref(cur) == eq_ptr && d == 0 {
            continue;
        }
        if !visited.insert((std::ptr::from_ref(cur), d)) {
            continue;
        }
        visit()?;
        nodes += 1;
        if nodes > 128 {
            return Some(None);
        }
        match cur {
            CanonicalTerm::Bound(i) if *i >= d => {
                let rel = *i - d;
                if rel == ix {
                    seen_x = true;
                } else if rel == iy {
                    seen_y = true;
                }
            }
            CanonicalTerm::Eq(ty, l, r) => {
                // Reject non-`Prop` equality literals outside `eq_ptr` so reflexivity, symmetry,
                // transitivity, and constructor injectivity (`f(x) = f(y) => x = y`) do not
                // crowd out true set/class/predicate extensionality (`∀z. P(z,x) <=> P(z,y) => x = y`).
                if *ty != CoreType::Prop
                    || matches!(
                        (l.as_ref(), r.as_ref()),
                        (CanonicalTerm::Bound(_), CanonicalTerm::Bound(_))
                    )
                {
                    other_var_eq = true;
                    break;
                }
                scan_stack.push((l, d));
                scan_stack.push((r, d));
            }
            CanonicalTerm::Not(a) => scan_stack.push((a, d)),
            CanonicalTerm::And(a, b)
            | CanonicalTerm::Or(a, b)
            | CanonicalTerm::Imp(a, b)
            | CanonicalTerm::App(a, b) => {
                scan_stack.push((a, d));
                scan_stack.push((b, d));
            }
            CanonicalTerm::Forall(_, b)
            | CanonicalTerm::Exists(_, b)
            | CanonicalTerm::Lam(_, b) => {
                scan_stack.push((b, d + 1));
            }
            _ => {}
        }
    }
    if other_var_eq || !seen_x || !seen_y {
        return Some(None);
    }
    Some(Some(eq_ty))
}

/// Reusable symbol-occurrence graph built in a single budgeted AST pass so
/// callers can evaluate multiple SInE tolerance/depth profiles without
/// re-traversing formulas.
pub(crate) struct SymbolGraph<G> {
    seed_syms: BTreeSet<Symbol<G>>,
    seed_premises: Vec<bool>,
    ext_premises: Vec<bool>,
    skip_premises: Vec<bool>,
    prem_syms: Vec<BTreeSet<Symbol<G>>>,
    occ: BTreeMap<Symbol<G>, usize>,
    def_head_by_prem: BTreeMap<usize, Symbol<G>>,
}

impl<G: Clone + Ord> SymbolGraph<G> {
    pub(crate) fn build<'a>(
        work_ctx: &ProofContext<G>,
        work_goal: &CanonicalTerm<G>,
        premises: impl ExactSizeIterator<Item = &'a CanonicalTerm<G>>,
        def_head_by_prem: BTreeMap<usize, Symbol<G>>,
        visit: impl FnMut() -> Option<()>,
    ) -> Option<Self>
    where
        G: 'a,
    {
        Self::build_with_skip(work_ctx, work_goal, premises, &[], def_head_by_prem, visit)
    }

    pub(crate) fn build_with_skip<'a>(
        work_ctx: &ProofContext<G>,
        work_goal: &CanonicalTerm<G>,
        premises: impl ExactSizeIterator<Item = &'a CanonicalTerm<G>>,
        skip: &[bool],
        def_head_by_prem: BTreeMap<usize, Symbol<G>>,
        mut visit: impl FnMut() -> Option<()>,
    ) -> Option<Self>
    where
        G: 'a,
    {
        let n = premises.len();
        if n == 0 {
            return Some(Self {
                seed_syms: BTreeSet::new(),
                seed_premises: Vec::new(),
                ext_premises: Vec::new(),
                skip_premises: Vec::new(),
                prem_syms: Vec::new(),
                occ: BTreeMap::new(),
                def_head_by_prem,
            });
        }
        let mut seed_syms: BTreeSet<Symbol<G>> = BTreeSet::new();
        let mut seed_eq_types: BTreeSet<CoreType> = BTreeSet::new();
        collect(work_goal, &mut seed_syms, Some(&mut seed_eq_types), &mut visit)?;
        for h in work_ctx.hypotheses() {
            collect(h.term(), &mut seed_syms, Some(&mut seed_eq_types), &mut visit)?;
        }

        let need_neg_seed =
            seed_syms.is_empty() && matches!(work_goal, CanonicalTerm::Falsum);
        let mut seed_premises = vec![false; n];
        let mut skip_premises = vec![false; n];
        let mut neg_count = 0usize;
        let mut prem_syms: Vec<BTreeSet<Symbol<G>>> = Vec::with_capacity(n);
        let mut ext_candidates: Vec<(usize, &CanonicalTerm<G>)> = Vec::new();
        let mut occ: BTreeMap<Symbol<G>, usize> = BTreeMap::new();
        for (ix, emb) in premises.enumerate() {
            if skip.get(ix).copied().unwrap_or(false) {
                skip_premises[ix] = true;
                prem_syms.push(BTreeSet::new());
                continue;
            }
            let mut syms = BTreeSet::new();
            let mut neg_eq_tys = BTreeSet::new();
            let track_eq = need_neg_seed;
            collect(
                emb,
                &mut syms,
                track_eq.then_some(&mut neg_eq_tys),
                &mut visit,
            )?;
            if need_neg_seed && is_all_negative_clause(emb, &mut visit)? {
                seed_premises[ix] = true;
                neg_count += 1;
                seed_eq_types.extend(neg_eq_tys);
            } else if (1..=4).contains(&syms.len())
                && matches!(emb, CanonicalTerm::Forall(_, _))
            {
                ext_candidates.push((ix, emb));
            }
            prem_syms.push(syms);
        }

        if need_neg_seed {
            let active_n = skip_premises.iter().filter(|&&s| !s).count();
            if neg_count > 0 && (neg_count <= 32 || neg_count * 10 <= active_n) {
                for (ix, syms) in prem_syms.iter().enumerate() {
                    if skip_premises[ix] {
                        continue;
                    }
                    if seed_premises[ix] {
                        for s in syms {
                            seed_syms.insert(s.clone());
                        }
                    } else if !def_head_by_prem.contains_key(&ix) {
                        for s in syms {
                            *occ.entry(s.clone()).or_insert(0) += 1;
                        }
                    }
                }
            } else {
                seed_premises.fill(false);
                seed_eq_types.clear();
            }
        } else {
            for (ix, syms) in prem_syms.iter().enumerate() {
                if !skip_premises[ix] && !def_head_by_prem.contains_key(&ix) {
                    for s in syms {
                        *occ.entry(s.clone()).or_insert(0) += 1;
                    }
                }
            }
        }

        let mut ext_premises = vec![false; n];
        if !seed_eq_types.is_empty() {
            let mut ext_idxs: Vec<usize> = Vec::new();
            for (ix, emb) in ext_candidates {
                if let Some(ty) = extensionality_eq_type(emb, &mut visit)? {
                    if seed_eq_types.contains(&ty) {
                        ext_idxs.push(ix);
                        if ext_idxs.len() > 8 {
                            break;
                        }
                    }
                }
            }
            if (1..=8).contains(&ext_idxs.len()) {
                for ix in ext_idxs {
                    ext_premises[ix] = true;
                }
            }
        }

        Some(Self {
            seed_syms,
            seed_premises,
            ext_premises,
            skip_premises,
            prem_syms,
            occ,
            def_head_by_prem,
        })
    }

    pub(crate) fn has_seed_syms(&self) -> bool {
        !self.seed_syms.is_empty()
    }

    pub(crate) fn has_seed_overlap(&self) -> bool {
        self.seed_syms
            .iter()
            .any(|s| self.occ.get(s).copied().unwrap_or(0) > 0)
    }

    #[cfg(feature = "guidance")]
    pub(crate) fn seed_syms(&self) -> &BTreeSet<Symbol<G>> {
        &self.seed_syms
    }

    #[cfg(feature = "guidance")]
    pub(crate) fn prem_syms(&self) -> &[BTreeSet<Symbol<G>>] {
        &self.prem_syms
    }

    #[cfg(feature = "guidance")]
    pub(crate) fn occ(&self) -> &BTreeMap<Symbol<G>, usize> {
        &self.occ
    }

    pub(crate) fn levels(
        &self,
        tol_tenths: usize,
        max_sgt: usize,
        max_depth: u8,
        vampire_disj: bool,
    ) -> Vec<u8> {
        let n = self.prem_syms.len();
        if n == 0 {
            return Vec::new();
        }
        if self.seed_syms.is_empty() {
            return (0..n)
                .map(|ix| if self.skip_premises[ix] { 255 } else { 0 })
                .collect();
        }

        let mut levels = vec![255u8; n];
        let mut triggers: BTreeMap<Symbol<G>, Vec<usize>> = BTreeMap::new();
        let mut depth1_ext_syms: Vec<Symbol<G>> = Vec::new();
        let tol = tol_tenths.max(10) as u64;
        for (ix, syms) in self.prem_syms.iter().enumerate() {
            if self.skip_premises[ix] {
                continue;
            }
            if self.seed_premises[ix] {
                levels[ix] = 0;
                continue;
            }
            if self.ext_premises[ix] {
                levels[ix] = 1;
                depth1_ext_syms.extend(syms.iter().cloned());
                continue;
            }
            if let Some(dh) = self.def_head_by_prem.get(&ix) {
                triggers.entry(dh.clone()).or_default().push(ix);
                continue;
            }
            if syms.is_empty() {
                levels[ix] = 1;
                continue;
            }
            let min_occ = syms
                .iter()
                .filter_map(|s| self.occ.get(s).copied())
                .filter(|&c| c > 0)
                .min()
                .unwrap_or(1);
            for s in syms {
                let c = self.occ.get(s).copied().unwrap_or(0);
                let triggers_sym = if vampire_disj {
                    c > 0 && (c <= max_sgt || (c as u64) * 10 <= (min_occ as u64) * tol)
                } else {
                    c > 0
                        && (c as u64) * 10 <= (min_occ as u64) * tol
                        && (c == min_occ || c <= max_sgt)
                };
                if triggers_sym {
                    triggers.entry(s.clone()).or_default().push(ix);
                }
            }
        }

        let mut active_syms = self.seed_syms.clone();
        let mut frontier: Vec<Symbol<G>> = active_syms.iter().cloned().collect();
        let mut triggered_any = false;
        for d in 1u8..=max_depth {
            let mut next_frontier: Vec<Symbol<G>> = Vec::new();
            for s in frontier {
                if let Some(idxs) = triggers.get(&s) {
                    for &ix in idxs {
                        if levels[ix] == 255 {
                            levels[ix] = d;
                            triggered_any = true;
                            for ns in &self.prem_syms[ix] {
                                if active_syms.insert(ns.clone()) {
                                    next_frontier.push(ns.clone());
                                }
                            }
                        }
                    }
                }
            }
            if d == 1 {
                for ns in depth1_ext_syms.drain(..) {
                    if active_syms.insert(ns.clone()) {
                        next_frontier.push(ns);
                    }
                }
            }
            if next_frontier.is_empty() {
                break;
            }
            frontier = next_frontier;
        }

        // Only fall back to level `0` when at least one active premise actually shares a
        // seed symbol (i.e. `max_sgt` was too tight), NOT when every active premise is
        // completely symbol-disjoint from a non-empty goal signature!
        if !triggered_any && self.has_seed_overlap() {
            for (ix, l) in levels.iter_mut().enumerate() {
                if !self.skip_premises[ix] && *l == 255 {
                    *l = 0;
                }
            }
        }
        levels
    }
}

pub(crate) fn levels_with_skip_info<'a, G: Clone + Ord + 'a>(
    work_ctx: &ProofContext<G>,
    work_goal: &CanonicalTerm<G>,
    premises: impl ExactSizeIterator<Item = &'a CanonicalTerm<G>>,
    skip: &[bool],
    def_head_by_prem: BTreeMap<usize, Symbol<G>>,
    visit: impl FnMut() -> Option<()>,
) -> Option<(Vec<u8>, bool)> {
    let graph = SymbolGraph::build_with_skip(
        work_ctx,
        work_goal,
        premises,
        skip,
        def_head_by_prem,
        visit,
    )?;
    let has_seeds = graph.has_seed_syms();
    Some((graph.levels(20, 12, 5, false), has_seeds))
}
