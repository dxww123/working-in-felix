//! Hosted declaration templates, formation contracts and guard checks.
use super::*;

impl ModuleDriver {
    /// Unified syntactic + semantic structure-opacity marker classifier for `Block::Defn`
    /// and `Block::Abbreviation` (`R13-G4-F1`, `R13-G6-B32`).
    ///
    /// Covers:
    /// 1. Explicit syntactic `StructAggregate` (including empty `\structure{}`),
    ///    `StructReduct`, and `StructReconstruction`.
    /// 2. Semantic fallback after visible abbreviation inlining, bounded iterative
    ///    head beta-reduction, and outer lambda peeling: non-empty record aggregates,
    ///    non-empty canonical record reducts, and aliases of existing `struct_globals`
    ///    returning `CoreType::Set` (covering identity-abbrev-wrapped aggregates,
    ///    `Defn::TypedConstant` lambdas, non-identity beta-redexes, and direct aliases).
    pub(super) fn compute_struct_body_marker(
        &self,
        expr_opt: Option<&felix_syntax::Expr>,
        def_term: &CanonicalTerm<GlobalId>,
        fn_ty: &CoreType,
    ) -> Option<String> {
        match expr_opt {
            Some(
                felix_syntax::Expr::StructAggregate(_, Some(app), _)
                | felix_syntax::Expr::StructReduct(_, app, _)
                | felix_syntax::Expr::StructReconstruction(_, app, _, _),
            ) => return Some(app.phrase.marker.0.clone()),
            Some(felix_syntax::Expr::StructAggregate(_, None, _))
                if self.structures.get("record").is_some() =>
            {
                return Some("record".to_string());
            }
            _ => {}
        }
        let inlined = crate::elaboration::inline_abbreviations_pub(
            def_term,
            self.visible_inline_abbreviations_ref(),
        )
        .unwrap_or_else(|_| def_term.clone());
        // Iteratively peel outer lambdas and head beta-reduce `(λx. body) arg ...`.
        let mut cur = inlined;
        let mut steps = 0usize;
        let mut inst_budget: u64 = 1_048_576;
        loop {
            while let CanonicalTerm::Lam(_, ref body) = cur {
                cur = (**body).clone();
            }
            if steps >= 4_096 {
                break;
            }
            let (head, args) = cur.application_spine();
            let CanonicalTerm::Lam(_, lam_body) = head else {
                break;
            };
            if args.is_empty() {
                break;
            }
            let arg0 = args[0].clone();
            let rest: Vec<CanonicalTerm<GlobalId>> =
                args[1..].iter().map(|a| (*a).clone()).collect();
            let (inst_res, rem) =
                felix_core::counted_instantiate_canonical(inst_budget, &arg0, lam_body.as_ref());
            inst_budget = rem;
            let Ok(mut next) = inst_res else {
                break;
            };
            for a in rest {
                next = CanonicalTerm::app(next, a);
            }
            cur = next;
            steps += 1;
        }
        let (all_sels, _, _) = self.structures.structure_boundary_sets();
        if let Some(entries) = recognize_record_aggregate(&cur) {
            if !entries.is_empty()
                && entries.iter().all(|(s, _)| all_sels.contains(s))
                && self.structures.get("record").is_some()
            {
                return Some("record".to_string());
            }
        }
        if let Some((_, sels)) = crate::elaboration::recognize_canonical_record_reduct(&cur) {
            if !sels.is_empty()
                && sels.iter().all(|s| all_sels.contains(s))
                && self.structures.get("record").is_some()
            {
                return Some("record".to_string());
            }
        }
        let mut res_ty = fn_ty;
        while let CoreType::Arrow(_, ret) = res_ty {
            res_ty = ret.as_ref();
        }
        if *res_ty == CoreType::Set {
            if let CanonicalTerm::Global(target_gid) = cur.application_spine().0 {
                if let Some(sm) = self.struct_globals.get(target_gid) {
                    return Some(sm.clone());
                }
            }
        }
        None
    }

    /// Collect `GlobalId`s of positive relation symbols whose left-hand host is `subject_name`
    /// in a `DefnHead::Noun` header (`Semantic.hs:1037`, `R14-G6-P2-7`).
    pub(super) fn collect_header_relation_gids_for_subject(
        &self,
        assumptions: &[felix_syntax::Asm],
        subject_name: &str,
    ) -> Vec<GlobalId> {
        let mut out = Vec::new();
        let mut push_rel = |rel: &felix_syntax::Relation| {
            if let felix_syntax::Relation::Symbol(_, sym, _) = rel {
                if let Some(info) = self.closure.lookup_name(&sym.marker.0) {
                    if self.is_module_visible(info.owner) && !out.contains(&info.id) {
                        out.push(info.id);
                    }
                }
            }
        };
        for asm in assumptions {
            match asm {
                felix_syntax::Asm::LetRelation(vs, rel, _) => {
                    if vs.iter().any(|v| v.name_key() == subject_name) {
                        push_rel(rel);
                    }
                }
                felix_syntax::Asm::Suppose(st) => {
                    let mut stk = vec![st];
                    while let Some(cur) = stk.pop() {
                        match cur {
                            felix_syntax::Stmt::Connected {
                                connective: felix_syntax::Connective::Conjunction,
                                left,
                                right,
                                ..
                            } => {
                                stk.push(right.as_ref());
                                stk.push(left.as_ref());
                            }
                            felix_syntax::Stmt::Formula(felix_syntax::Formula::Chain(
                                felix_syntax::Chain::Base {
                                    lhs,
                                    sign: felix_syntax::Sign::Positive,
                                    relation,
                                    ..
                                },
                            )) => {
                                if lhs.iter().any(|e| {
                                    matches!(e, felix_syntax::Expr::Var(v) if v.name_key() == subject_name)
                                }) {
                                    push_rel(relation);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// Validate a `Set`-typed term occurrence inside a hosted `Defn` formation contract
    /// matching Haskell `Elaboration.hs:5804-5864` (`sourceTemplate`, `R14-G6-P2-7`):
    /// rejects ordered pairs `(A, B)`, non-closed `Sep`/`Repl`/`ISetLfp`/`LogicalSelect`/`Lam`,
    /// and global providers that themselves carry a formation contract or recursion precondition.
    fn validate_hosted_source_template(
        &self,
        term: &CanonicalTerm<GlobalId>,
        arity: usize,
        depth: usize,
    ) -> Result<(), CheckingError> {
        let reject = |reason: &str| {
            CheckingError::Elaboration(ElaborationError::UnsupportedSyntax(format!(
                "unsupported term in guarded transparent definition header ({reason})"
            )))
        };
        let mut stk = vec![(term, depth)];
        while let Some((cur, d)) = stk.pop() {
            match cur {
                CanonicalTerm::Bound(_) | CanonicalTerm::OpaqueInteger(_) => {}
                CanonicalTerm::Global(gid) => {
                    if self.formation_contracts.contains_key(gid)
                        || self.recursive_preconditions.contains_key(gid)
                    {
                        return Err(reject("contracted provider"));
                    }
                }
                CanonicalTerm::Intrinsic(tag) => match tag {
                    CoreIntrinsicTag::OrderedPair => {
                        return Err(reject("ordered pair"));
                    }
                    CoreIntrinsicTag::Empty
                    | CoreIntrinsicTag::PairSet
                    | CoreIntrinsicTag::FamilyUnion
                    | CoreIntrinsicTag::PowerSet
                    | CoreIntrinsicTag::FirstProjection
                    | CoreIntrinsicTag::SecondProjection
                    | CoreIntrinsicTag::UnivOf
                    | CoreIntrinsicTag::GlobalChoice => {}
                    CoreIntrinsicTag::Sep
                    | CoreIntrinsicTag::Repl
                    | CoreIntrinsicTag::ISetLfp
                    | CoreIntrinsicTag::Member => {
                        let mut free = std::collections::BTreeSet::new();
                        collect_free_indices_under(cur, arity + d, &mut free);
                        if !free.is_empty() {
                            return Err(reject("non-closed comprehension or fixpoint"));
                        }
                    }
                },
                CanonicalTerm::App(_, _) => {
                    let (head, args) = cur.application_spine();
                    match head {
                        CanonicalTerm::Intrinsic(CoreIntrinsicTag::OrderedPair) => {
                            return Err(reject("ordered pair"));
                        }
                        CanonicalTerm::Intrinsic(
                            CoreIntrinsicTag::Sep
                            | CoreIntrinsicTag::Repl
                            | CoreIntrinsicTag::ISetLfp,
                        )
                        | CanonicalTerm::LogicalSelect(_)
                        | CanonicalTerm::Lam(_, _) => {
                            let mut free = std::collections::BTreeSet::new();
                            collect_free_indices_under(cur, arity + d, &mut free);
                            if !free.is_empty() {
                                return Err(reject("non-closed comprehension or selection"));
                            }
                        }
                        CanonicalTerm::Global(gid) => {
                            if self.formation_contracts.contains_key(gid)
                                || self.recursive_preconditions.contains_key(gid)
                            {
                                return Err(reject("contracted provider"));
                            }
                            for a in args {
                                stk.push((a, d));
                            }
                        }
                        CanonicalTerm::Intrinsic(
                            CoreIntrinsicTag::Empty
                            | CoreIntrinsicTag::PairSet
                            | CoreIntrinsicTag::FamilyUnion
                            | CoreIntrinsicTag::PowerSet
                            | CoreIntrinsicTag::FirstProjection
                            | CoreIntrinsicTag::SecondProjection
                            | CoreIntrinsicTag::UnivOf
                            | CoreIntrinsicTag::GlobalChoice,
                        ) => {
                            for a in args {
                                stk.push((a, d));
                            }
                        }
                        _ => {
                            let mut free = std::collections::BTreeSet::new();
                            collect_free_indices_under(cur, arity + d, &mut free);
                            if !free.is_empty() {
                                return Err(reject("non-provider term"));
                            }
                        }
                    }
                }
                CanonicalTerm::LogicalSelect(_) | CanonicalTerm::Lam(_, _) => {
                    let mut free = std::collections::BTreeSet::new();
                    collect_free_indices_under(cur, arity + d, &mut free);
                    if !free.is_empty() {
                        return Err(reject("non-closed selection or lambda"));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn validate_hosted_atomic_guard(
        &self,
        atom: &CanonicalTerm<GlobalId>,
        arity: usize,
        depth: usize,
    ) -> Result<(), CheckingError> {
        let inner = match atom {
            CanonicalTerm::Not(a) => a.as_ref(),
            other => other,
        };
        let (head, args) = inner.application_spine();
        if *head == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member) && args.len() == 2 {
            self.validate_hosted_source_template(args[0], arity, depth)?;
            self.validate_hosted_source_template(args[1], arity, depth)?;
        } else if let CanonicalTerm::Global(gid) = head {
            if let Some(info) = self.closure.lookup_id(*gid) {
                let mut ty = &info.core_type;
                for a in args {
                    if let CoreType::Arrow(arg_ty, ret_ty) = ty {
                        if **arg_ty == CoreType::Set {
                            self.validate_hosted_source_template(a, arity, depth)?;
                        }
                        ty = ret_ty.as_ref();
                    } else {
                        break;
                    }
                }
            }
        }
        Ok(())
    }

    /// Validate a compiled formation header guard leaf per Haskell `Elaboration.hs:5784-5791`
    /// & `Notion/SourceEvidence.hs:140-174` (`R15-G6-P2-3`):
    /// - `LeafAtom` (signed `Member` or `Global` proposition application): validate `Set` args.
    /// - `LeafUniversal` (`∀Set. ...` whose entire body is `UniversalBody`: `Forall(Set, _)` /
    ///   `Imp(AtomTree, _)` / `AtomTree`): validate `Set` args of every atom at its binder depth.
    /// - `LeafResidual` (`Or`, top-level `Imp`, `Exists`, `Eq`, non-`Set` `Forall`, opaque `Not`,
    ///   or any `Forall(Set, _)` whose body falls outside `UniversalBody`): accepted verbatim.
    pub(in crate::declaration) fn validate_hosted_guard_leaf(
        &self,
        leaf: &CanonicalTerm<GlobalId>,
        arity: usize,
    ) -> Result<(), CheckingError> {
        fn is_signed_atom(t: &CanonicalTerm<GlobalId>) -> bool {
            let inner = match t {
                CanonicalTerm::Not(a) => a.as_ref(),
                other => other,
            };
            match inner {
                CanonicalTerm::Global(_) => true,
                CanonicalTerm::App(_, _) => {
                    let (head, args) = inner.application_spine();
                    (*head == CanonicalTerm::Intrinsic(CoreIntrinsicTag::Member) && args.len() == 2)
                        || matches!(head, CanonicalTerm::Global(_))
                }
                _ => false,
            }
        }
        fn collect_atom_tree<'a>(
            root: &'a CanonicalTerm<GlobalId>,
            depth: usize,
            out: &mut Vec<(&'a CanonicalTerm<GlobalId>, usize)>,
        ) -> bool {
            let mut stk = vec![root];
            while let Some(cur) = stk.pop() {
                match cur {
                    CanonicalTerm::And(l, r) => {
                        stk.push(r.as_ref());
                        stk.push(l.as_ref());
                    }
                    other if is_signed_atom(other) => out.push((other, depth)),
                    _ => return false,
                }
            }
            true
        }
        fn collect_universal_body<'a>(
            mut cur: &'a CanonicalTerm<GlobalId>,
            mut depth: usize,
            out: &mut Vec<(&'a CanonicalTerm<GlobalId>, usize)>,
        ) -> bool {
            loop {
                match cur {
                    CanonicalTerm::Forall(CoreType::Set, body) => {
                        depth += 1;
                        cur = body.as_ref();
                    }
                    CanonicalTerm::Imp(guard, rest) => {
                        if !collect_atom_tree(guard.as_ref(), depth, out) {
                            return false;
                        }
                        cur = rest.as_ref();
                    }
                    other => return collect_atom_tree(other, depth, out),
                }
            }
        }

        let mut top = vec![leaf];
        while let Some(cur) = top.pop() {
            match cur {
                CanonicalTerm::And(l, r) => {
                    top.push(r.as_ref());
                    top.push(l.as_ref());
                }
                CanonicalTerm::Forall(CoreType::Set, body) => {
                    let mut atoms = Vec::new();
                    if collect_universal_body(body.as_ref(), 1, &mut atoms) {
                        for (atom, d) in atoms {
                            self.validate_hosted_atomic_guard(atom, arity, d)?;
                        }
                    }
                    // Non-`UniversalBody` universals lower to `LeafResidual` verbatim.
                }
                other if is_signed_atom(other) => {
                    self.validate_hosted_atomic_guard(other, arity, 0)?;
                }
                // `LeafResidual` (`Truth`, `Falsum`, `Or`, `Imp`, `Exists`, `Eq`,
                // non-`Set` `Forall`, opaque `Not`, etc.) accepted verbatim.
                _ => {}
            }
        }
        Ok(())
    }

    /// Compile a non-recursive hosted `Defn` formation contract from elaborated header
    /// assumptions (`G6-B24`, mirroring Haskell `Elaboration.hs:5549-5585, 5705-5708, 5804-5864`).
    /// For `DefnHead::Noun`, strips positive atomic predicates whose distinguished host
    /// argument (`Bound(subject_db)`) is the noun's subject (`isPreservedNounBase`).
    pub(super) fn build_hosted_formation_contract(
        &self,
        arity: usize,
        raw_guards: &[CanonicalTerm<GlobalId>],
        noun_subject_db: Option<usize>,
        noun_rel_gids: &[GlobalId],
    ) -> Result<Option<RecursivePrecondition>, CheckingError> {
        if raw_guards.is_empty() {
            return Ok(None);
        }
        let mut unique: Vec<CanonicalTerm<GlobalId>> = Vec::new();
        let mut stack: Vec<CanonicalTerm<GlobalId>> = Vec::new();
        let visible_inline = self.visible_inline_abbreviations_ref();
        for g in raw_guards {
            let expanded = crate::elaboration::inline_abbreviations(g, visible_inline, 0)
                .map_err(CheckingError::Elaboration)?;
            stack.push(expanded);
            while let Some(cur) = stack.pop() {
                match cur {
                    CanonicalTerm::Truth => {}
                    CanonicalTerm::And(ref l, ref r) => {
                        let rc = (**r).clone();
                        let lc = (**l).clone();
                        stack.push(rc);
                        stack.push(lc);
                    }
                    leaf => {
                        if let Some(subj) = noun_subject_db {
                            if self.is_preserved_noun_base_leaf(&leaf, subj, noun_rel_gids) {
                                continue;
                            }
                        }
                        self.validate_hosted_guard_leaf(&leaf, arity)?;
                        if !unique.contains(&leaf) {
                            unique.push(leaf);
                        }
                    }
                }
            }
        }
        if unique.is_empty() {
            Ok(None)
        } else {
            Ok(Some(RecursivePrecondition {
                arity,
                requirements: unique,
            }))
        }
    }

    /// Mirrors Haskell `Elaboration.hs:5570-5585` (`isPreservedNounBase`) and
    /// `Semantic.hs:1035-1039` (`RelationNotionHead`).
    fn is_preserved_noun_base_leaf(
        &self,
        leaf: &CanonicalTerm<GlobalId>,
        subject_db: usize,
        noun_rel_gids: &[GlobalId],
    ) -> bool {
        let subj = CanonicalTerm::Bound(subject_db);
        if let CanonicalTerm::App(lhs, _) = leaf {
            if let CanonicalTerm::App(intr, elem) = lhs.as_ref() {
                if **intr == CanonicalTerm::Intrinsic(felix_core::CoreIntrinsicTag::Member) {
                    return **elem == subj;
                }
            }
        }
        if let Some((focus, _)) = crate::record_proofs::recognize_record_exact_global_shape(leaf) {
            return focus == subj;
        }
        let (head, args) = leaf.application_spine();
        if let CanonicalTerm::Global(gid) = head {
            if args.len() >= 2 && noun_rel_gids.contains(gid) && args[args.len() - 2] == &subj {
                return true;
            }
            if args.first().copied() == Some(&subj) {
                if self
                    .structures
                    .is_visible_structure_predicate_application(leaf)
                {
                    return true;
                }
                if let Some(info) = self.closure.lookup_id(*gid) {
                    let n = info.name.as_str();
                    if n.starts_with("noun:")
                        || n.starts_with("adj:")
                        || n.starts_with("verb:")
                        || n.starts_with("struct:")
                    {
                        return true;
                    }
                }
            }
        }
        false
    }
}
