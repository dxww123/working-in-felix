//! Characteristic equations for unordered pairs and unions are consumed
//! as actual premises. Even singleton membership uses the same case rule.
use super::*;

pub(super) fn binary<G>(term: &Term<G>, tag: Tag) -> Option<(&Term<G>, &Term<G>)> {
    let Term::App(f, b) = term else {
        return None;
    };
    let Term::App(op, a) = f.as_ref() else {
        return None;
    };
    matches!(op.as_ref(), Term::Intrinsic(t) if *t == tag).then_some((a, b))
}

fn union<G>(set: &Term<G>) -> Option<(&Term<G>, &Term<G>)> {
    let Term::App(f, family) = set else {
        return None;
    };
    if !matches!(f.as_ref(), Term::Intrinsic(Tag::FamilyUnion)) {
        return None;
    }
    binary(family, Tag::PairSet)
}

pub(super) fn constructor<G>(term: &Term<G>) -> bool {
    binary(term, Tag::PairSet).is_some() || union(term).is_some()
}

fn member<G: Clone>(item: &Term<G>, set: &Term<G>) -> Term<G> {
    Term::app(
        Term::app(Term::Intrinsic(Tag::Member), item.clone()),
        set.clone(),
    )
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    /// Resolve a local equality followed by a constructor equation. The
    /// returned equality is used explicitly to transport membership.
    fn expansion(&mut self, ctx: &Context<G>, set: &Term<G>) -> Option<Proof<G>> {
        if constructor(set) || matches!(set, Term::Intrinsic(Tag::Empty)) {
            return None;
        }
        if let Some(def) = self.rule(ctx, Set, set) {
            return Some(def);
        }
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            let Term::Eq(Set, a, b) = h.term() else {
                continue;
            };
            if a.as_ref() != set {
                continue;
            }
            if constructor(b) {
                return self.rec.use_hypothesis_in(ctx, i).ok();
            }
            if let Some(def) = self.rule(ctx, Set, b) {
                let alias = self.rec.use_hypothesis_in(ctx, i).ok()?;
                return self.rec.prove_trans_in(ctx, alias, def).ok();
            }
        }
        None
    }

    fn congruence(&mut self, ctx: &Context<G>, item: &Term<G>, eq: Proof<G>) -> Option<Proof<G>> {
        let pred = Term::app(Term::Intrinsic(Tag::Member), item.clone());
        let refl = self.rec.prove_refl(&ctx.scoped_term(&pred).ok()?).ok()?;
        self.rec.prove_cong_app(refl, eq).ok()
    }

    pub(super) fn eliminate_member(
        &mut self,
        ctx: &Context<G>,
        mut pf: Proof<G>,
    ) -> Option<Proof<G>> {
        let (item, set) = binary(pf.statement().term(), Tag::Member)?;
        // Prefer a cited pointwise characterization over an equality
        // that unfolds the same set into another constructor tree.
        if !constructor(set) {
            if let Some(eq) = self.rule(ctx, Prop, pf.statement().term()) {
                return self.rec.prove_eq_mp(eq, pf).ok();
            }
        }
        if let Some(eq) = self.expansion(ctx, set) {
            let cong = self.congruence(ctx, item, eq)?;
            pf = self.rec.prove_eq_mp(cong, pf).ok()?;
        }
        let eq = self.rule(ctx, Prop, pf.statement().term())?;
        let split = self.rec.prove_eq_mp(eq, pf.clone()).ok()?;
        let (item, set) = binary(pf.statement().term(), Tag::Member)?;
        let parts =
            if let (Some((a, b)), Term::Exists(Set, _)) = (union(set), split.statement().term()) {
                self.split_union(ctx, item, a, b, split)?
            } else {
                split
            };
        if let Term::Or(a, b) = parts.statement().term() {
            if a == b {
                let same = ctx.scoped_term(a).ok()?;
                let local = self
                    .rec
                    .use_hypothesis_in(&ctx.extend_hypothesis(same.clone()), 0)
                    .ok()?;
                let id = self.rec.prove_imp_intro(same, local).ok()?;
                return self.rec.prove_or_elim_in(ctx, parts, id.clone(), id).ok();
            }
        }
        Some(parts)
    }

    /// From x in union({A,B}), open the intermediate set S. Its membership
    /// in {A,B} gives S=A or S=B, transporting x in S in each branch.
    fn split_union(
        &mut self,
        ctx: &Context<G>,
        item: &Term<G>,
        a: &Term<G>,
        b: &Term<G>,
        witness: Proof<G>,
    ) -> Option<Proof<G>> {
        let Term::Exists(Set, body) = witness.statement().term() else {
            return None;
        };
        let binder = ctx.extend_binder(Set);
        let hyp = binder.scoped_term(body).ok()?;
        let inner = binder.extend_hypothesis(hyp.clone());
        let both = self.rec.use_hypothesis_in(&inner, 0).ok()?;
        let family = self.rec.prove_and_left(both).ok()?;
        let cases = self.rule(&inner, Prop, family.statement().term())?;
        let disj = self.rec.prove_eq_mp(cases, family).ok()?;
        let Term::Or(left, right) = disj.statement().term() else {
            return None;
        };
        let x = shift_canonical(1, 0, item);
        let mut branch = |equality: &Term<G>, other: &Term<G>, first: bool| {
            let side = inner.scoped_term(equality).ok()?;
            let local = inner.extend_hypothesis(side.clone());
            let eq = self.rec.use_hypothesis_in(&local, 0).ok()?;
            let both = self.rec.use_hypothesis_in(&local, 1).ok()?;
            let inside = self.rec.prove_and_right(both).ok()?;
            let cong = self.congruence(&local, &x, eq)?;
            let direct = self.rec.prove_eq_mp(cong, inside).ok()?;
            let alternative = local
                .scoped_term(&member(&x, &shift_canonical(1, 0, other)))
                .ok()?;
            let sum = if first {
                self.rec.prove_or_left_in(&local, direct, alternative)
            } else {
                self.rec.prove_or_right_in(&local, alternative, direct)
            }
            .ok()?;
            self.rec.prove_imp_intro(side, sum).ok()
        };
        let l = branch(left, b, true)?;
        let r = branch(right, a, false)?;
        let result = self.rec.prove_or_elim_in(&inner, disj, l, r).ok()?;
        let arrow = self.rec.prove_imp_intro(hyp, result).ok()?;
        let target = Term::or(member(item, a), member(item, b));
        self.rec
            .prove_exists_elim_in(ctx, witness, ctx.scoped_term(&target).ok()?, arrow)
            .ok()
    }

    pub(super) fn candidates(&mut self, ctx: &Context<G>, set: &Term<G>) -> Option<Vec<Term<G>>> {
        let mark = self.rec.import_mark();
        let expansion = self.expansion(ctx, set);
        // This expansion supplies search terms only. A successful witness
        // will obtain a fresh, fully justified membership derivation.
        self.rec.rollback_imports(mark);
        let mut todo = vec![expansion.as_ref().and_then(rhs).unwrap_or(set)];
        let mut out = Vec::new();
        while let Some(current) = todo.pop() {
            if !self.budget.consume_work(1) || todo.len() > MAX_ITEMS || out.len() > 3 * MAX_ITEMS {
                return None;
            }
            if let Some((a, b)) = union(current) {
                todo.push(b);
                todo.push(a);
            } else if let Some((a, b)) = binary(current, Tag::PairSet) {
                for elem in [a, b] {
                    if out.contains(elem) {
                        continue;
                    }
                    if let Some((l, r)) = binary(elem, Tag::OrderedPair) {
                        out.push(l.clone());
                        out.push(r.clone());
                    }
                    out.push(elem.clone());
                }
            }
        }
        Some(out)
    }

    pub(super) fn introduce_member(
        &mut self,
        ctx: &Context<G>,
        item: &Term<G>,
        set: &Term<G>,
    ) -> Option<Proof<G>> {
        let expansion = self.expansion(ctx, set);
        let target = expansion.as_ref().and_then(rhs).unwrap_or(set);
        let inside = self.insert(ctx, item, target, 0)?;
        if let Some(eq) = expansion {
            let cong = self.congruence(ctx, item, eq)?;
            self.reverse_mp(ctx, cong, inside)
        } else {
            Some(inside)
        }
    }

    fn compare(
        &mut self,
        ctx: &Context<G>,
        item: &Term<G>,
        candidate: &Term<G>,
    ) -> Option<Proof<G>> {
        if let Some(pf) = self.equality(ctx, item, candidate) {
            return Some(pf);
        }
        let (a, b) = binary(item, Tag::OrderedPair)?;
        let (u, v) = binary(candidate, Tag::OrderedPair)?;
        let left = self.equality(ctx, a, u)?;
        let right = self.equality(ctx, b, v)?;
        let op = ctx.scoped_term(&Term::Intrinsic(Tag::OrderedPair)).ok()?;
        let refl = self.rec.prove_refl(&op).ok()?;
        let partial = self.rec.prove_cong_app(refl, left).ok()?;
        self.rec.prove_cong_app(partial, right).ok()
    }

    fn insert(
        &mut self,
        ctx: &Context<G>,
        item: &Term<G>,
        set: &Term<G>,
        depth: usize,
    ) -> Option<Proof<G>> {
        if depth > MAX_ITEMS || !self.budget.consume_work(1) {
            return None;
        }
        if let Some(i) = ctx
            .hypotheses()
            .iter()
            .position(|h| binary(h.term(), Tag::Member) == Some((item, set)))
        {
            return self.rec.use_hypothesis_in(ctx, i).ok();
        }
        if let Some((a, b)) = binary(set, Tag::PairSet) {
            let (first, pf) = if let Some(left) = self.compare(ctx, item, a) {
                (true, left)
            } else {
                (false, self.compare(ctx, item, b)?)
            };
            let law = self.rule(ctx, Prop, &member(item, set))?;
            let Term::Or(l, r) = rhs(&law)? else {
                return None;
            };
            let sum = if first {
                self.rec.prove_or_left_in(ctx, pf, ctx.scoped_term(r).ok()?)
            } else {
                self.rec
                    .prove_or_right_in(ctx, ctx.scoped_term(l).ok()?, pf)
            }
            .ok()?;
            return self.reverse_mp(ctx, law, sum);
        }
        let (a, b) = union(set)?;
        let (witness, inside) =
            if let Some(left) = self.attempt(|s| s.insert(ctx, item, a, depth + 1)) {
                (a, left)
            } else {
                (b, self.insert(ctx, item, b, depth + 1)?)
            };
        let Term::App(_, family) = set else {
            return None;
        };
        let outer = self.insert(ctx, witness, family, depth + 1)?;
        let both = self.rec.prove_and_intro(outer, inside).ok()?;
        let law = self.rule(ctx, Prop, &member(item, set))?;
        let Term::Exists(Set, body) = rhs(&law)? else {
            return None;
        };
        let exists = self
            .rec
            .prove_exists_intro_in(
                ctx,
                ctx.scoped_term(witness).ok()?,
                ctx.extend_binder(Set).scoped_term(body).ok()?,
                both,
            )
            .ok()?;
        self.reverse_mp(ctx, law, exists)
    }
}
