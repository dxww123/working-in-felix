//! Construct proofs of transparent alias equalities and transport.
use super::*;

impl ModuleDriver {
    /// Derive `∀x1..xm. g1(a1..ak) = g2(a1..ak)` purely inside `felix_kernel` when `g1` and `g2`
    /// have visible unguarded transparent definitions sharing identical binder types and canonical
    /// body (`R15-G6-P1-6`, Haskell `Identity.hs:422-442` `transparentObjectId`).
    pub(super) fn try_prove_transparent_alias_eq(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        auto_imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        let mut inner_ctx = ctx.clone();
        let mut inner_goal = goal.clone();
        let mut binders: Vec<(ProofContext<GlobalId>, CoreType)> = Vec::new();
        while let Some((ty, body)) = felix_core::open_scoped_forall(&inner_goal) {
            let parent = inner_ctx.clone();
            inner_ctx = inner_ctx.extend_binder(ty.clone());
            binders.push((parent, ty));
            inner_goal = body;
        }
        let CanonicalTerm::Eq(_, lhs, rhs) = inner_goal.term() else {
            return None;
        };
        if lhs == rhs {
            return None;
        }
        let (CanonicalTerm::Global(g1), args1) = lhs.application_spine() else {
            return None;
        };
        let (CanonicalTerm::Global(g2), args2) = rhs.application_spine() else {
            return None;
        };
        if g1 == g2 || args1.len() != args2.len() || !args1.iter().zip(&args2).all(|(a, b)| a == b)
        {
            return None;
        }
        let (name1, d1) = self.visible_definition_fact(*g1)?;
        let (name2, d2) = self.visible_definition_fact(*g2)?;
        if excluded_premises
            .iter()
            .any(|ex| ex == d1.term() || ex == d2.term())
        {
            return None;
        }
        fn peel_foralls(
            mut t: &CanonicalTerm<GlobalId>,
        ) -> (Vec<CoreType>, &CanonicalTerm<GlobalId>) {
            let mut tys = Vec::new();
            while let CanonicalTerm::Forall(ty, body) = t {
                tys.push(ty.clone());
                t = body.as_ref();
            }
            (tys, t)
        }
        let (btys1, body1) = peel_foralls(d1.term());
        let (btys2, body2) = peel_foralls(d2.term());
        if btys1 != btys2 {
            return None;
        }
        let (CanonicalTerm::Eq(ty1, l1, r1), CanonicalTerm::Eq(ty2, l2, r2)) = (body1, body2)
        else {
            return None;
        };
        if ty1 != ty2 || r1 != r2 {
            return None;
        }
        let is_canonical_lhs = |t: &CanonicalTerm<GlobalId>, g: GlobalId, arity: usize| -> bool {
            let (head, largs) = t.application_spine();
            *head == CanonicalTerm::Global(g)
                && largs.len() == arity
                && largs
                    .iter()
                    .enumerate()
                    .all(|(i, a)| **a == CanonicalTerm::Bound(arity - 1 - i))
        };
        let pointwise = btys1.len() == args1.len();
        let exact_zero = btys1.is_empty();
        if !pointwise && !exact_zero {
            return None;
        }
        if !is_canonical_lhs(l1, *g1, btys1.len()) || !is_canonical_lhs(l2, *g2, btys2.len()) {
            return None;
        }
        let saved_auto = auto_imports.len();
        let ix1 = auto_imports.intern(self.selected_fact(name1, d1));
        let ix2 = auto_imports.intern(self.selected_fact(name2, d2));
        let mut p1 = felix_kernel::imported_proof(&inner_ctx, ix1, d1);
        let mut p2 = felix_kernel::imported_proof(&inner_ctx, ix2, d2);
        let build = (|| -> Option<BuiltProof<GlobalId>> {
            if pointwise {
                for arg in &args1 {
                    let arg_sc = inner_ctx.scoped_term(arg).ok()?;
                    p1 = felix_kernel::forall_elimination_proof(p1, arg_sc.clone()).ok()?;
                    p2 = felix_kernel::forall_elimination_proof(p2, arg_sc).ok()?;
                }
            }
            let p2_sym = crate::kernel_helpers::eq_sym(&inner_ctx, p2).ok()?;
            let mut eq_pf = crate::kernel_helpers::eq_trans(&inner_ctx, p1, p2_sym).ok()?;
            if !pointwise {
                for arg in &args1 {
                    let arg_sc = inner_ctx.scoped_term(arg).ok()?;
                    let arg_refl = felix_kernel::equality_reflexivity_proof(arg_sc).ok()?;
                    eq_pf = felix_kernel::equality_congruence_application_proof(eq_pf, arg_refl)
                        .ok()?;
                }
            }
            for (parent, ty) in binders.into_iter().rev() {
                eq_pf = felix_kernel::forall_introduction_proof(&parent, ty, eq_pf).ok()?;
            }
            (eq_pf.statement().term() == goal.term()).then_some(eq_pf)
        })();
        if build.is_none() {
            auto_imports.truncate(saved_auto);
        }
        build
    }

    /// Extract the `(binder_types, eq_type, canonical_rhs, def_fact)` signature of a
    /// visible unguarded transparent definition `∀x1..xk. g(x1..xk) = rhs` (`R16-G6-P1-3`).
    #[allow(clippy::type_complexity)]
    fn transparent_alias_signature(
        &self,
        gid: GlobalId,
        excluded_premises: &[CanonicalTerm<GlobalId>],
    ) -> Option<(
        Vec<CoreType>,
        CoreType,
        CanonicalTerm<GlobalId>,
        (&str, &FrozenCheckedCore<GlobalId>),
    )> {
        let (name, df) = self.visible_definition_fact(gid)?;
        if excluded_premises.iter().any(|ex| ex == df.term()) {
            return None;
        }
        let mut cur = df.term();
        let mut btys = Vec::new();
        while let CanonicalTerm::Forall(ty, body) = cur {
            btys.push(ty.clone());
            cur = body.as_ref();
        }
        let CanonicalTerm::Eq(eq_ty, lhs, rhs) = cur else {
            return None;
        };
        let (head, largs) = lhs.application_spine();
        let arity = btys.len();
        if *head != CanonicalTerm::Global(gid)
            || largs.len() != arity
            || !largs
                .iter()
                .enumerate()
                .all(|(i, a)| **a == CanonicalTerm::Bound(arity - 1 - i))
        {
            return None;
        }
        Some((btys, eq_ty.clone(), (**rhs).clone(), (name, df)))
    }

    /// Derive a kernel-replayed closed theorem `∀x1..xk. g1(x1..xk) = g2(x1..xk)` for two
    /// distinct visible unguarded transparent definitions with identical binder signature
    /// and canonical body (`R16-G6-P1-3`, Haskell `Identity.hs:417-443`).
    fn build_transparent_alias_closed_eq(
        &self,
        g1: GlobalId,
        g2: GlobalId,
        excluded_premises: &[CanonicalTerm<GlobalId>],
    ) -> Option<FrozenCheckedCore<GlobalId>> {
        if g1 == g2 {
            return None;
        }
        let (btys1, eq_ty1, rhs1, (_, d1)) =
            self.transparent_alias_signature(g1, excluded_premises)?;
        let (btys2, eq_ty2, rhs2, (_, d2)) =
            self.transparent_alias_signature(g2, excluded_premises)?;
        if btys1 != btys2 || eq_ty1 != eq_ty2 || rhs1 != rhs2 {
            return None;
        }
        let gt = self.closure.global_typing();
        let root_ctx = ProofContext::root(self.foundation.clone(), gt);
        let mut ctx_stack = vec![root_ctx.clone()];
        let mut cur_ctx = root_ctx.clone();
        for ty in &btys1 {
            cur_ctx = cur_ctx.extend_binder(ty.clone());
            ctx_stack.push(cur_ctx.clone());
        }
        let imports = [d1.clone(), d2.clone()];
        let mut p1 = felix_kernel::imported_proof(&cur_ctx, felix_kernel::ImportIx(0), d1);
        let mut p2 = felix_kernel::imported_proof(&cur_ctx, felix_kernel::ImportIx(1), d2);
        let arity = btys1.len();
        for i in 0..arity {
            let v = cur_ctx
                .scoped_term(&CanonicalTerm::Bound(arity - 1 - i))
                .ok()?;
            p1 = felix_kernel::forall_elimination_proof(p1, v.clone()).ok()?;
            p2 = felix_kernel::forall_elimination_proof(p2, v).ok()?;
        }
        let p2_sym = crate::kernel_helpers::eq_sym(&cur_ctx, p2).ok()?;
        let mut eq_pf = crate::kernel_helpers::eq_trans(&cur_ctx, p1, p2_sym).ok()?;
        for (idx, ty) in btys1.into_iter().enumerate().rev() {
            eq_pf = felix_kernel::forall_introduction_proof(&ctx_stack[idx], ty, eq_pf).ok()?;
        }
        crate::record_proofs::replay_checked_proof(&root_ctx, &imports, &eq_pf).ok()
    }

    /// Lazily and incrementally synchronize the O(1) lookup table of multi-member visible
    /// unguarded transparent-definition alias classes (`R17-G7-P1-3`, `R18-G7-P1-4`, `R19-G7-P1-3`).
    fn sync_transparent_alias_cache(&self) {
        let vis_ptr = self
            .visible_modules
            .as_ref()
            .map_or(0usize, |m| std::sync::Arc::as_ptr(m) as usize);
        let def_len = self.definition_facts.len();
        let mut cache = self.transparent_alias_cache.borrow_mut();
        if !self.search_order.same_view(&cache.order) {
            // A seed's equivalence classes are semantic. Its choice of
            // representative may belong to a different consumer order.
            let TransparentAliasCache {
                groups,
                canon_by_gid,
                order,
                ..
            } = &mut *cache;
            for group in groups.values().filter(|group| group.len() > 1) {
                let &canon = group
                    .iter()
                    .min_by_key(|&&id| self.search_order.global(id))
                    .unwrap();
                for &id in group {
                    canon_by_gid.insert(id, canon);
                }
            }
            *order = self.search_order.clone();
        }
        if cache.indexed_def_len == def_len
            && cache.indexed_visible_ptr == vis_ptr
            && cache.dirty_owners.is_empty()
        {
            return;
        }
        let full_scan = cache.indexed_visible_ptr != vis_ptr || def_len < cache.indexed_def_len;
        if full_scan {
            cache.clear();
            cache.indexed_visible_ptr = vis_ptr;
        }
        let cache_ref = &mut *cache;
        let index_one = |cache_ref: &mut TransparentAliasCache, g: GlobalId| {
            if !cache_ref.seen_gids.insert(g) {
                return;
            }
            if let Some((btys, eq_ty, rhs, _)) = self.transparent_alias_signature(g, &[]) {
                let members = cache_ref.groups.entry((btys, eq_ty, rhs)).or_default();
                members.push(g);
                if members.len() >= 2 {
                    let canon = *members
                        .iter()
                        .min_by_key(|&&id| self.search_order.global(id))
                        .unwrap();
                    if members.len() == 2 || g == canon {
                        for &m in members.iter() {
                            cache_ref.canon_by_gid.insert(m, canon);
                        }
                    } else {
                        cache_ref.canon_by_gid.insert(g, canon);
                    }
                }
            }
        };
        if full_scan {
            for &g in self.definition_facts.keys() {
                index_one(cache_ref, g);
            }
        } else {
            let mut owners = std::mem::take(&mut cache_ref.dirty_owners);
            if !owners.contains(&self.current_module) {
                owners.push(self.current_module);
            }
            for owner in owners {
                for (&g, _) in self.definition_facts.range(GlobalId::owner_range(owner)) {
                    index_one(cache_ref, g);
                }
            }
            // Fallback safety net: if an out-of-band definition was inserted under another owner,
            // finish scanning any remaining unseen definitions.
            if cache_ref.seen_gids.len() < def_len {
                for &g in self.definition_facts.keys() {
                    index_one(cache_ref, g);
                }
            }
        }
        cache_ref.indexed_def_len = def_len;
    }

    /// Build `∀x1..xk. g1(x1..xk) = g2(x1..xk)` directly inside `ctx` using the ACTUAL
    /// registered `d1`, `d2` facts pushed into `auto_imports` (`R17-G4-P1-1`), so
    /// `note_used_imports_safety` automatically preserves all escape & ATP provenance.
    pub(in crate::declaration) fn build_transparent_alias_eq_in_ctx(
        &self,
        ctx: &ProofContext<GlobalId>,
        g1: GlobalId,
        g2: GlobalId,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        auto_imports: &mut ProofImports,
    ) -> Option<BuiltProof<GlobalId>> {
        if g1 == g2 {
            return None;
        }
        let (btys1, eq_ty1, rhs1, (name1, d1)) =
            self.transparent_alias_signature(g1, excluded_premises)?;
        let (btys2, eq_ty2, rhs2, (name2, d2)) =
            self.transparent_alias_signature(g2, excluded_premises)?;
        if btys1 != btys2 || eq_ty1 != eq_ty2 || rhs1 != rhs2 {
            return None;
        }
        let ix1 = auto_imports.intern(self.selected_fact(name1, d1));
        let ix2 = auto_imports.intern(self.selected_fact(name2, d2));
        let mut ctx_stack = vec![ctx.clone()];
        let mut cur_ctx = ctx.clone();
        for ty in &btys1 {
            cur_ctx = cur_ctx.extend_binder(ty.clone());
            ctx_stack.push(cur_ctx.clone());
        }
        let mut p1 = felix_kernel::imported_proof(&cur_ctx, ix1, d1);
        let mut p2 = felix_kernel::imported_proof(&cur_ctx, ix2, d2);
        let arity = btys1.len();
        for i in 0..arity {
            let v = cur_ctx
                .scoped_term(&CanonicalTerm::Bound(arity - 1 - i))
                .ok()?;
            p1 = felix_kernel::forall_elimination_proof(p1, v.clone()).ok()?;
            p2 = felix_kernel::forall_elimination_proof(p2, v).ok()?;
        }
        let p2_sym = crate::kernel_helpers::eq_sym(&cur_ctx, p2).ok()?;
        let mut eq_pf = crate::kernel_helpers::eq_trans(&cur_ctx, p1, p2_sym).ok()?;
        for (idx, ty) in btys1.into_iter().enumerate().rev() {
            eq_pf = felix_kernel::forall_introduction_proof(&ctx_stack[idx], ty, eq_pf).ok()?;
        }
        Some(eq_pf)
    }

    /// Collect kernel-certified identity axioms `∀x.. g1(x..) = g2(x..)` for all visible
    /// identically-defined transparent definition pairs in the given order (`R16-G6-P1-3`,
    /// `R17-G7-P1-3` O(1) cache fast-path).
    pub(super) fn collect_transparent_alias_eq_premises(
        &self,
        pairs: Vec<(GlobalId, GlobalId)>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
    ) -> Vec<(String, FrozenCheckedCore<GlobalId>)> {
        let mut out = Vec::new();
        for (first, other) in pairs {
            if let Some(eq_fact) =
                self.build_transparent_alias_closed_eq(first, other, excluded_premises)
            {
                out.push((
                    format!("\0__transparent_alias_{}_{}", first.0, other.0),
                    eq_fact,
                ));
            }
        }
        out
    }

    /// Collect matching `(g1, g2)` transparent-alias pairs occurring in `gids` for
    /// in-context kernel proof construction (`R17-G4-P1-1`, `R17-G7-P1-3`).
    pub(in crate::declaration) fn collect_transparent_alias_pairs(
        &self,
        gids: &[GlobalId],
    ) -> Vec<(GlobalId, GlobalId)> {
        self.sync_transparent_alias_cache();
        let cache = self.transparent_alias_cache.borrow();
        if cache.canon_by_gid.is_empty() {
            return Vec::new();
        }
        // One ranking for premise emission and both proof transport paths.
        let mut by_canon = BTreeMap::<u64, BTreeSet<GlobalId>>::new();
        for &g in gids {
            if let Some(&canon) = cache.canon_by_gid.get(&g) {
                by_canon
                    .entry(self.search_order.global(canon))
                    .or_default()
                    .insert(g);
            }
        }
        let mut pairs = Vec::new();
        for members in by_canon.into_values().filter(|group| group.len() > 1) {
            let mut it = self.search_order.globals(&members).into_iter();
            let first = it.next().unwrap();
            pairs.extend(it.map(|other| (first, other)));
        }
        pairs
    }

    /// An application can reuse the checked *value* of another visible
    /// provider. It cannot adopt its side conditions, argument positions or
    /// predicate identity. The notion engine replays both equations at the
    /// actual arguments, including the nullary case.
    pub(in crate::declaration) fn provider_equations(
        &self,
        gid: GlobalId,
        arity: usize,
    ) -> Option<crate::notion::ProviderEquations> {
        self.sync_transparent_alias_cache();
        let cache = self.transparent_alias_cache.borrow();
        cache.canon_by_gid.get(&gid)?;
        let (types, result, rhs, (_, source)) = self.transparent_alias_signature(gid, &[])?;
        if result != CoreType::Set || types.len() != arity {
            return None;
        }
        let members = cache.groups.get(&(types, result, rhs))?;
        let mut peers: Vec<_> = members
            .iter()
            .copied()
            .filter(|id| *id != gid)
            .filter_map(|id| Some((id, self.visible_definition_fact(id)?.1.clone())))
            .collect();
        peers.sort_by_key(|(id, _)| self.search_order.global(*id));
        Some(crate::notion::ProviderEquations {
            source: source.clone(),
            peers,
        })
    }

    /// Prove `from_pf : from_term` transports to `to_term` purely in `felix_kernel` using
    /// ONLY kernel-certified identities `∀x.. g1(x..) = g2(x..)` between visible unguarded
    /// transparent definitions sharing identical binder signature and canonical body
    /// (`R16-G6-P1-3`, `R17-G4-P1-1` provenance-preserving direct `d1`/`d2` imports,
    /// `R17-G7-P1-3` O(1) cache fast-path).
    pub(in crate::declaration) fn try_transport_via_transparent_aliases(
        &self,
        ctx: &ProofContext<GlobalId>,
        from_pf: BuiltProof<GlobalId>,
        to_goal: &ScopedCheckedCore<GlobalId>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        auto_imports: &mut ProofImports,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        if from_pf.statement().term() == to_goal.term() {
            return Ok(Some(from_pf));
        }
        self.sync_transparent_alias_cache();
        if self
            .transparent_alias_cache
            .borrow()
            .canon_by_gid
            .is_empty()
        {
            return Ok(None);
        }
        let mut gids = Vec::new();
        collect_global_ids(from_pf.statement().term(), &mut gids);
        collect_global_ids(to_goal.term(), &mut gids);
        let pairs = self.collect_transparent_alias_pairs(&gids);
        let alias_canon = pairs.iter().map(|&(first, other)| (other, first)).collect();
        if pairs.is_empty()
            || !terms_equal_modulo_alias_map(
                from_pf.statement().term(),
                to_goal.term(),
                &alias_canon,
            )
        {
            return Ok(None);
        }
        // Cite the registered `d1` and `d2` definitions in `auto_imports` so alias
        // proofs preserve the `safety_by_fact` and `requests_by_fact` records.
        let saved_auto = auto_imports.len();
        let mut ctx_alias_pfs = Vec::with_capacity(pairs.len());
        let mut alias_eq_terms = Vec::with_capacity(pairs.len());
        for (g1, g2) in pairs {
            if let Some(pf) =
                self.build_transparent_alias_eq_in_ctx(ctx, g1, g2, excluded_premises, auto_imports)
            {
                alias_eq_terms.push(pf.statement().term().clone());
                ctx_alias_pfs.push(pf);
            }
        }
        if ctx_alias_pfs.is_empty() {
            auto_imports.truncate(saved_auto);
            return Ok(None);
        }
        // Prove `eq_1 → ... → eq_k → (from_term =_Prop to_term)` inside an isolated context
        // having ZERO of `ctx`'s hypotheses and ZERO imports (only `alias_eq_terms` as
        // hypotheses), so `AndElim`/`FalsumElim`/weakening can NEVER fire!
        let mut binder_tys_outer_first: Vec<CoreType> = ctx.types().iter().cloned().collect();
        binder_tys_outer_first.reverse();
        let mut base_iso = ProofContext::root(self.foundation.clone(), ctx.global_typing().clone());
        for ty in &binder_tys_outer_first {
            base_iso = base_iso.extend_binder(ty.clone());
        }
        let mut iso_ctx = base_iso;
        let mut scoped_eq_hyps = Vec::with_capacity(alias_eq_terms.len());
        for t in &alias_eq_terms {
            let Some(sc) = iso_ctx.scoped_term(t).ok() else {
                auto_imports.truncate(saved_auto);
                return Ok(None);
            };
            iso_ctx = iso_ctx.extend_hypothesis(sc.clone());
            scoped_eq_hyps.push(sc);
        }
        let Some(eq_goal) = iso_ctx
            .scoped_term(&CanonicalTerm::eq_term(
                CoreType::Prop,
                from_pf.statement().term().clone(),
                to_goal.term().clone(),
            ))
            .ok()
        else {
            auto_imports.truncate(saved_auto);
            return Ok(None);
        };
        let fast_budget = ObviousBudget {
            focused_work_limit: 50_000,
            refutation_work_limit: 50_000,
            ground_term_limit: 4_096,
            branch_node_limit: 32,
            rule_instance_limit: 128,
            ..ObviousBudget::default()
        };
        // Archive only the isolated equality proof. The actual definition
        // citations and their provenance must be rebuilt on every check.
        let report = crate::proof_archive::local::run(
            crate::proof_archive::local::Kind::AliasTransport,
            ObviousRequest {
                ctx: &iso_ctx,
                imports: &[],
                definition_map: None,
                definition_views: &[],
                local_def_outer_positions: &[],
                notions: None,
                auto_imports: None,
                goal: &eq_goal,
                requirement: ProofRequirement::AnyObviousProof,
                budget: fast_budget,
                policy: SearchPolicy::production(),
                max_depth: 5,
            },
            None,
        )
        .inspect_err(|_| auto_imports.truncate(saved_auto))?;
        let Ok(mut iso_pf) = report.result else {
            auto_imports.truncate(saved_auto);
            return Ok(None);
        };
        for hyp_sc in scoped_eq_hyps.into_iter().rev() {
            let Ok(next) = felix_kernel::implication_introduction_proof(hyp_sc, iso_pf) else {
                auto_imports.truncate(saved_auto);
                return Ok(None);
            };
            iso_pf = next;
        }
        let mut eq_from_to = iso_pf.weaken_hypotheses(ctx.hypotheses().len());
        for alias_pf in ctx_alias_pfs {
            let Ok(next) = felix_kernel::implication_elimination_proof(eq_from_to, alias_pf) else {
                auto_imports.truncate(saved_auto);
                return Ok(None);
            };
            eq_from_to = next;
        }
        match felix_kernel::equality_modus_ponens_proof(eq_from_to, from_pf) {
            Ok(res) => Ok(Some(res)),
            Err(_) => {
                auto_imports.truncate(saved_auto);
                Ok(None)
            }
        }
    }

    pub(in crate::declaration) fn try_prove_transparent_alias_from_hyp(
        &self,
        ctx: &ProofContext<GlobalId>,
        goal: &ScopedCheckedCore<GlobalId>,
        excluded_premises: &[CanonicalTerm<GlobalId>],
        auto_imports: &mut ProofImports,
    ) -> Result<Option<BuiltProof<GlobalId>>, CheckingError> {
        self.sync_transparent_alias_cache();
        // Zero-allocation prefilter (`R18-G7-P1-4`): find matching hypothesis indices
        // strictly modulo `canon_by_gid` before building any `BuiltProof` or collecting
        // global sets, and skip immediately if `goal` mentions no aliased global.
        let matching_hyps: Vec<usize> = {
            let cache = self.transparent_alias_cache.borrow();
            if cache.canon_by_gid.is_empty() {
                return Ok(None);
            }
            let goal_t = goal.term();
            let mut stack = vec![goal_t];
            let mut seen_ptrs = std::collections::HashSet::new();
            let mut goal_has_alias = false;
            while let Some(cur) = stack.pop() {
                if !seen_ptrs.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
                    continue;
                }
                match cur {
                    CanonicalTerm::Global(g) => {
                        if cache.canon_by_gid.contains_key(g) {
                            goal_has_alias = true;
                            break;
                        }
                    }
                    CanonicalTerm::App(a, b)
                    | CanonicalTerm::And(a, b)
                    | CanonicalTerm::Or(a, b)
                    | CanonicalTerm::Imp(a, b)
                    | CanonicalTerm::Eq(_, a, b) => {
                        stack.push(a);
                        stack.push(b);
                    }
                    CanonicalTerm::Not(a)
                    | CanonicalTerm::Lam(_, a)
                    | CanonicalTerm::Forall(_, a)
                    | CanonicalTerm::Exists(_, a) => stack.push(a),
                    _ => {}
                }
            }
            if !goal_has_alias {
                return Ok(None);
            }
            ctx.hypotheses()
                .iter()
                .enumerate()
                .filter_map(|(h_ix, h)| {
                    terms_equal_modulo_alias_map(h.term(), goal_t, &cache.canon_by_gid)
                        .then_some(h_ix)
                })
                .collect()
        };
        for h_ix in matching_hyps {
            let Ok(hp) = hypothesis_proof(ctx, HypothesisIx(h_ix)) else {
                continue;
            };
            if let Some(pf) = self.try_transport_via_transparent_aliases(
                ctx,
                hp,
                goal,
                excluded_premises,
                auto_imports,
            )? {
                return Ok(Some(pf));
            }
        }
        Ok(None)
    }
}

fn terms_equal_modulo_alias_map(
    a: &CanonicalTerm<GlobalId>,
    b: &CanonicalTerm<GlobalId>,
    alias_canon: &std::collections::HashMap<GlobalId, GlobalId>,
) -> bool {
    let mut stack: Vec<(&CanonicalTerm<GlobalId>, &CanonicalTerm<GlobalId>)> = vec![(a, b)];
    let mut seen: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    while let Some((x, y)) = stack.pop() {
        if std::ptr::eq(x, y) {
            continue;
        }
        let key = (
            x as *const CanonicalTerm<GlobalId> as usize,
            y as *const CanonicalTerm<GlobalId> as usize,
        );
        if !seen.insert(key) {
            continue;
        }
        match (x, y) {
            (CanonicalTerm::Bound(i), CanonicalTerm::Bound(j)) if i == j => {}
            (CanonicalTerm::Global(ga), CanonicalTerm::Global(gb))
                if alias_canon.get(ga).copied().unwrap_or(*ga)
                    == alias_canon.get(gb).copied().unwrap_or(*gb) => {}
            (CanonicalTerm::Intrinsic(ta), CanonicalTerm::Intrinsic(tb)) if ta == tb => {}
            (CanonicalTerm::LogicalSelect(ta), CanonicalTerm::LogicalSelect(tb)) if ta == tb => {}
            (CanonicalTerm::OpaqueInteger(na), CanonicalTerm::OpaqueInteger(nb)) if na == nb => {}
            (CanonicalTerm::Falsum, CanonicalTerm::Falsum)
            | (CanonicalTerm::Truth, CanonicalTerm::Truth) => {}
            (CanonicalTerm::Not(xa), CanonicalTerm::Not(ya)) => stack.push((xa, ya)),
            (CanonicalTerm::Lam(ta, xa), CanonicalTerm::Lam(tb, ya))
            | (CanonicalTerm::Forall(ta, xa), CanonicalTerm::Forall(tb, ya))
            | (CanonicalTerm::Exists(ta, xa), CanonicalTerm::Exists(tb, ya))
                if ta == tb =>
            {
                stack.push((xa, ya));
            }
            (CanonicalTerm::App(x1, x2), CanonicalTerm::App(y1, y2))
            | (CanonicalTerm::And(x1, x2), CanonicalTerm::And(y1, y2))
            | (CanonicalTerm::Or(x1, x2), CanonicalTerm::Or(y1, y2))
            | (CanonicalTerm::Imp(x1, x2), CanonicalTerm::Imp(y1, y2)) => {
                stack.push((x2, y2));
                stack.push((x1, y1));
            }
            (CanonicalTerm::Eq(ta, x1, x2), CanonicalTerm::Eq(tb, y1, y2)) if ta == tb => {
                stack.push((x2, y2));
                stack.push((x1, y1));
            }
            _ => return false,
        }
    }
    true
}

#[test]
fn transparent_alias_transport_replays_from_an_isolated_local_frame() {
    use crate::certificates::GlobalNames;
    use crate::declaration::tests::check_snippet;
    use crate::proof_archive::with_archive;
    use felix_syntax::Lexicon;

    ModuleDriver::prewarm_kernel_bases();
    let names = Arc::new(GlobalNames::new([(1, [1; 32])]).unwrap());
    let run = |existing: Option<&[u8]>| {
        let mut driver = ModuleDriver::new();
        driver.enter_module(1, &[1]).unwrap();
        let mut lexicon = Lexicon::builtins();
        check_snippet(
            &mut driver,
            &mut lexicon,
            r"\begin{definition}\label{alias_left} $\aliasleft = \emptyset$. \end{definition}
              \begin{definition}\label{alias_right} $\aliasright = \emptyset$. \end{definition}",
        )
        .unwrap();
        let before = felix_kernel::replay_counters();
        let (result, archive) = with_archive(names.clone(), existing, || {
            check_snippet(
                &mut driver,
                &mut lexicon,
                r"\begin{theorem}\label{alias_transfer}
                      Let $X$ be a set.
                      Suppose $\aliasleft \in X$. Then $\aliasright \in X$.
                  \end{theorem}
                  \begin{proof} Follows by \auto. \end{proof}",
            )
        });
        result.unwrap();
        let after = felix_kernel::replay_counters();
        driver.finish_module().unwrap();
        (archive.unwrap(), (after.0 - before.0, after.1 - before.1))
    };
    let (cold, checked) = run(None);
    assert_eq!((cold.obvious_searches, cold.obvious_hits), (1, 0));
    let (hot, replayed) = run(Some(&cold.bytes));
    assert!(hot.hit);
    assert_eq!((hot.obvious_searches, hot.obvious_hits), (0, 1));
    assert_eq!(checked, replayed);
    assert!(
        replayed.0 >= 2,
        "both the alias proof and theorem must replay"
    );
    let (repaired, _) = run(Some(&cold.bytes[..cold.bytes.len() / 4]));
    assert!(!repaired.hit);
    assert_eq!((repaired.obvious_searches, repaired.obvious_hits), (1, 0));
    assert_eq!(repaired.bytes, cold.bytes);
}

#[test]
fn speculative_solver_hint_does_not_record_alias_premises() {
    use crate::certificates::GlobalNames;
    use crate::declaration::tests::check_snippet;
    use crate::proof_archive::{local, with_archive};
    use felix_syntax::Lexicon;

    ModuleDriver::prewarm_kernel_bases();
    let names = Arc::new(GlobalNames::new([(1, [1; 32])]).unwrap());
    let run = |existing: Option<&[u8]>| {
        let mut driver = ModuleDriver::new();
        driver.set_internal_solver_config(felix_solver::SolverConfig::enabled_default());
        driver.enter_module(1, &[1]).unwrap();
        let mut lexicon = Lexicon::builtins();
        check_snippet(
            &mut driver,
            &mut lexicon,
            r"
            \begin{definition}\label{alias_left} $\aliasleft = \emptyset$. \end{definition}
            \begin{definition}\label{alias_right} $\aliasright = \emptyset$. \end{definition}
        ",
        )
        .unwrap();
        let before = felix_kernel::replay_counters();
        let (result, archive) = with_archive(names.clone(), existing, || {
            check_snippet(
                &mut driver,
                &mut lexicon,
                r"
                \begin{theorem}\label{same_alias} $\aliasleft=\aliasright$. \end{theorem}
                \begin{proof} Follows by \auto. \end{proof}
            ",
            )
        });
        result.unwrap();
        let after = felix_kernel::replay_counters();
        driver.finish_module().unwrap();
        let archive = archive.unwrap();
        (archive.records, after.0 - before.0, archive.bytes)
    };
    // This goal resolves locally. An unrelated marker cannot add helper
    // derivations when the speculative lookup cannot supply a solution.
    let (_, hint) = with_archive(names.clone(), None, local::record_solver_route);
    let cold = run(None);
    let trial = run(Some(&hint.unwrap().bytes));
    assert_eq!(trial.0, cold.0);
    assert_eq!(trial.1, cold.1);
    assert_eq!(trial.2, cold.2);
}
