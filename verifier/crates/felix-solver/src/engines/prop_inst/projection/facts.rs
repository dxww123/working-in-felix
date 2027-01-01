use super::*;
pub(super) mod bundle;
mod chaining;
pub(super) mod coordinate_chain;
pub(super) mod choice;
pub(super) mod composition;
pub(super) mod comprehension;
pub(super) mod constructors;
pub(super) mod contract;
pub(super) mod correlate;
mod embedded;
pub(super) mod coordinates;
pub(super) mod indexed;
pub(super) mod equational;
pub(super) mod evaluated_law;
pub(super) mod evaluation;
pub(super) mod excluded;
pub(super) mod graph_forms;
mod output_aliases;
pub(super) mod packages;
mod quantified;
pub(super) mod range;
pub(super) mod image_iff;
pub(super) mod rows;
pub(super) mod structures;
pub(super) mod unpack;
pub(super) mod witness_map;
pub(super) mod shared;
pub(super) mod witness_alias;

type Equations<G> = BTreeMap<Term<G>, Vec<(Term<G>, usize, bool)>>;

pub(super) struct Local<'a, G> {
    pub(super) ctx: &'a ProofContext<G>,
    pool: FactPool<G>,
    equations: Equations<G>,
}

impl<'a, G: Clone + Ord> Local<'a, G> {
    pub(super) fn new(ctx: &'a ProofContext<G>, budget: &mut BudgetTracker) -> Option<Self> {
        Self::populate(ctx, budget, true)
    }

    /// Retain direct facts and projections, leaving quantified rules
    /// for goal-directed instantiation. Eager specialization can form
    /// a Cartesian product of the inputs of nested local implications.
    pub(super) fn projected(ctx: &'a ProofContext<G>, budget: &mut BudgetTracker) -> Option<Self> {
        Self::populate(ctx, budget, false)
    }

    fn populate(ctx: &'a ProofContext<G>, budget: &mut BudgetTracker, eager: bool) -> Option<Self> {
        let mut pool = FactPool::new();
        for (i, h) in ctx.hypotheses().iter().enumerate() {
            pool.insert(h.term().clone(), FactOrigin::Hyp(i))?;
        }
        Self::from_pool(ctx, budget, eager, pool)
    }

    fn from_pool(
        ctx: &'a ProofContext<G>,
        budget: &mut BudgetTracker,
        eager: bool,
        mut pool: FactPool<G>,
    ) -> Option<Self> {
        let mut equations = BTreeMap::<Term<G>, Vec<_>>::new();
        let mut id = 0;
        while id < pool.facts.len() {
            let term = pool.facts[id].term.clone();
            if let Some((classical, a, b)) = extract_conj(&term) {
                let (l, r) = if classical {
                    (
                        FactOrigin::ImpFalsumAndLeft(id),
                        FactOrigin::ImpFalsumAndRight(id),
                    )
                } else {
                    (FactOrigin::AndLeft(id), FactOrigin::AndRight(id))
                };
                pool.insert(a.clone(), l)?;
                pool.insert(b.clone(), r)?;
            } else if let Term::Eq(CoreType::Set | CoreType::Arrow(..), a, b) = &term {
                if a != b {
                    equations.entry(a.as_ref().clone()).or_default().push((
                        b.as_ref().clone(),
                        id,
                        false,
                    ));
                    equations.entry(b.as_ref().clone()).or_default().push((
                        a.as_ref().clone(),
                        id,
                        true,
                    ));
                }
            } else if eager {
                if let Term::Forall(CoreType::Set, body) = &term {
                    Self::specialize(ctx, &mut pool, id, body, budget)?;
                }
            }
            id += 1;
        }
        Some(Self {
            ctx,
            pool,
            equations,
        })
    }

    fn specialize(
        ctx: &ProofContext<G>,
        pool: &mut FactPool<G>,
        id: usize,
        body: &Term<G>,
        budget: &mut BudgetTracker,
    ) -> Option<()> {
        let mut binders = 1;
        let mut body = body;
        while let Term::Forall(CoreType::Set, b) = body {
            binders += 1;
            if binders > MAX_DEPTH {
                return Some(());
            }
            body = b;
        }
        let Term::Imp(guard, _) = body else {
            return Some(());
        };
        if !matches!(guard.as_ref(), Term::App(..) | Term::And(..)) {
            return Some(());
        }
        // Newly introduced hypotheses precede the outer context. Avoid a
        // Cartesian product of every local rule with all ambient facts.
        for h in ctx.hypotheses().iter().take(MAX_DEPTH) {
            if std::mem::discriminant(guard.as_ref()) != std::mem::discriminant(h.term()) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; binders];
            if !match_pattern(guard, h.term(), binders, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let instance = instantiate_many(body, &args);
            let Term::Imp(_, result) = &instance else {
                return None;
            };
            let result = result.as_ref().clone();
            let rule = pool.insert(instance, FactOrigin::ForallElim(id, args))?;
            let source = pool.find(h.term())?;
            pool.insert(result, FactOrigin::ImpElim(rule, source))?;
        }
        Some(())
    }

    /// Infer parameters hidden in equality guards only if the same local
    /// equation agrees with the arguments fixed by the conclusion.
    pub(super) fn bind_from_equalities(
        &self,
        mut rule: &Term<G>,
        slots: &mut [Option<Term<G>>],
        budget: &mut BudgetTracker,
    ) -> Option<()> {
        while let Term::Forall(_, b) = rule {
            rule = b;
        }
        while let Term::Imp(guard, b) = rule {
            rule = b;
            if !matches!(guard.as_ref(), Term::Eq(CoreType::Set, ..)) {
                continue;
            }
            for h in self.ctx.hypotheses() {
                if !matches!(h.term(), Term::Eq(CoreType::Set, ..)) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut next = slots.to_vec();
                if self.matches(guard, h.term(), &mut next, MAX_DEPTH) {
                    slots.clone_from_slice(&next);
                    break;
                }
            }
            if slots.iter().all(Option::is_some) {
                break;
            }
        }
        Some(())
    }

    pub(super) fn matches(
        &self,
        p: &Term<G>,
        t: &Term<G>,
        slots: &mut [Option<Term<G>>],
        depth: usize,
    ) -> bool {
        if depth == 0 {
            return false;
        }
        // Repeated parameters may occur under different but provably
        // equal local names. Application below materializes the congruence.
        if let Term::Bound(i) = p {
            if *i < slots.len() {
                if let Some(bound) = &slots[slots.len() - 1 - i] {
                    return self.compatible(bound, t, depth);
                }
            }
        }
        if matches!(p, Term::Global(_) | Term::Intrinsic(_)) && self.compatible(p, t, 1) {
            return true;
        }
        if let (Term::Eq(ty, a, b), Term::Eq(other, x, y)) = (p, t) {
            return ty == other
                && self.matches(a, x, slots, depth - 1)
                && self.matches(b, y, slots, depth - 1);
        }
        if matches!(p, Term::App(..) | Term::Lam(..)) {
            if let Some(aliases) = self.equations.get(t) {
                // An oriented definition gives the canonical expansion.
                // Reverse aliases remain available when no definition fits.
                for (a, _, _) in aliases
                    .iter()
                    .filter(|e| !e.2)
                    .chain(aliases.iter().filter(|e| e.2))
                {
                    let mut alt = slots.to_vec();
                    if match_pattern(p, a, slots.len(), 0, &mut alt) {
                        slots.clone_from_slice(&alt);
                        return true;
                    }
                }
            }
            if let Term::App(f, x) = p {
                return matches!(t,Term::App(g,y) if self.matches(f,g,slots,depth-1) && self.matches(x,y,slots,depth-1));
            }
        }
        match_pattern(p, t, slots.len(), 0, slots)
    }

    pub(super) fn compatible(&self, a: &Term<G>, b: &Term<G>, depth: usize) -> bool {
        if a == b
            || self
                .equations
                .get(a)
                .is_some_and(|v| v.iter().any(|(t, _, _)| t == b))
        {
            return true;
        }
        if depth == 0 {
            return false;
        }
        matches!((a,b),(Term::App(f,x),Term::App(g,y)) if self.compatible(f,g,depth-1)&&self.compatible(x,y,depth-1))
    }

    pub(super) fn congruence(
        &mut self,
        a: &Term<G>,
        b: &Term<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if a == b {
            return rec.prove_refl(&self.ctx.scoped_term(a).ok()?).ok();
        }
        if let Some((_, i, flip)) = self
            .equations
            .get(a)
            .and_then(|eq| eq.iter().find(|(x, _, _)| x == b))
        {
            let pf = self.pool.materialize(*i, self.ctx, rec).ok()?;
            return if *flip {
                rec.prove_symm_in(self.ctx, pf).ok()
            } else {
                Some(pf)
            };
        }
        let (Term::App(f, x), Term::App(g, y)) = (a, b) else {
            return None;
        };
        let fp = self.congruence(f, g, rec)?;
        let xp = self.congruence(x, y, rec)?;
        rec.prove_cong_app(fp, xp).ok()
    }

    pub(super) fn direct(
        &mut self,
        t: &Term<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (_, i, _) = self.equations.get(t)?.iter().find(|(_, _, rev)| !*rev)?;
        self.pool.materialize(*i, self.ctx, rec).ok()
    }

    pub(super) fn known(
        &mut self,
        t: &Term<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(i) = self.pool.find(t) {
            return self.pool.materialize(i, self.ctx, rec).ok();
        }
        if matches!(t, Term::Forall(..) | Term::Eq(CoreType::Set, ..)) {
            return self.quantified(t, rec);
        }
        if !matches!(t, Term::App(..)) {
            return None;
        }
        let id = self.pool.facts.iter().position(|f| {
            matches!(f.term, Term::App(..)) && self.compatible(&f.term, t, MAX_DEPTH)
        })?;
        let fact = self.pool.materialize(id, self.ctx, rec).ok()?;
        let cong = self.congruence(fact.statement().term(), t, rec)?;
        rec.prove_eq_mp(cong, fact).ok()
    }

    pub(super) fn discard_cache(&mut self) {
        self.pool.rollback_cache(0);
    }
}

impl<G: Clone + Ord> Local<'_, G> {
    /// Index only closed, unconditional equalities. The proof origin
    /// preserves the premise slot for reconstruction on the winning path.
    pub(super) fn import_equations(
        &mut self,
        rec: &ProofReconstructor<'_, G>,
        budget: &mut BudgetTracker,
    ) -> Option<()> {
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            if !budget.consume_work(1) {
                return None;
            }
            let Term::Eq(CoreType::Set, a, b) = p.fact.term() else {
                continue;
            };
            let id = self
                .pool
                .insert(p.fact.term().clone(), FactOrigin::Premise(i))?;
            for (x, y, rev) in [(a, b, false), (b, a, true)] {
                self.equations.entry(x.as_ref().clone()).or_default().push((
                    y.as_ref().clone(),
                    id,
                    rev,
                ));
            }
        }
        Some(())
    }
}

impl<G: Clone + Ord> Local<'_, G> {
    pub(super) fn bridge_alias(
        &mut self,
        a: &Term<G>,
        b: &Term<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (value, id, rev) = self
            .equations
            .get(b)?
            .iter()
            .find(|(v, _, _)| self.compatible(a, v, MAX_DEPTH))
            .cloned()?;
        let left = self.congruence(a, &value, rec)?;
        let mut right = self.pool.materialize(id, self.ctx, rec).ok()?;
        if !rev {
            right = rec.prove_symm_in(self.ctx, right).ok()?;
        }
        rec.prove_trans_in(self.ctx, left, right).ok()
    }
}
