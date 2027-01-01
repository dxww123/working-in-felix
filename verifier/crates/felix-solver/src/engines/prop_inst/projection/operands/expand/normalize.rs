use super::*;

struct Projection<G> {
    index: usize,
    pattern: Term<G>,
    result: Term<G>,
    n: usize,
    steps: usize,
}

pub(super) struct Expansion<'a, 'ctx, G> {
    local: &'a mut Local<'ctx, G>,
    cache: BTreeMap<Term<G>, BuiltProof<G>>,
    heads: BTreeSet<(Term<G>, usize)>,
    projected: Vec<Projection<G>>,
    pub(super) reduce: bool,
}

impl<'a, 'ctx, G: Clone + Ord> Expansion<'a, 'ctx, G> {
    pub(super) fn new(local: &'a mut Local<'ctx, G>, rec: &ProofReconstructor<'_, G>) -> Self {
        let mut heads = BTreeSet::new();
        let mut projected = Vec::new();
        for p in rec.premises().iter().take(MAX_RULES) {
            let (n, _, out) = conclusion(p.fact.term());
            if n > MAX_DEPTH {
                continue;
            }
            if let Term::Eq(CoreType::Set, l, _) = out {
                // A rewrite rule must determine all its own parameters.
                // Keep equations requiring a larger context as goal rules.
                let mut slots = vec![None; n];
                if !match_pattern(l, l, n, 0, &mut slots) || slots.iter().any(Option::is_none) {
                    continue;
                }
                let (head, args) = l.application_spine();
                if !args.is_empty() {
                    heads.insert((head.clone(), args.len()));
                }
            }
        }
        for (index, h) in local.ctx.hypotheses().iter().enumerate() {
            let (n, steps, t) = conclusion(h.term());
            if n == 0 || n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
                continue;
            }
            let Some(parts) = backchain::quantified::conjuncts(t) else {
                continue;
            };
            for result in parts {
                if let Term::Eq(CoreType::Set, l, _) = result {
                    if projected.len() >= MAX_POOL_FACTS {
                        break;
                    }
                    projected.push(Projection {
                        index,
                        pattern: l.as_ref().clone(),
                        result: result.clone(),
                        n,
                        steps,
                    });
                }
            }
        }
        Self {
            local,
            cache: BTreeMap::new(),
            heads,
            projected,
            reduce: false,
        }
    }

    /// Build each conversion once. Limit both the recursion depth and the
    /// number of distinct subterms to keep cyclic local equations bounded.
    pub(super) fn expand(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let Some(pf) = self.cache.get(t) {
            return Some(pf.clone());
        }
        if self.cache.len() >= MAX_POOL_FACTS {
            return None;
        }
        let ctx = self.local.ctx;
        let pf = if let Some(first) = self.step(t, budget, rec) {
            let Term::Eq(_, _, next) = first.statement().term() else {
                return None;
            };
            if next.as_ref() == t {
                return None;
            }
            let last = self.expand(next, budget, rec, depth - 1)?;
            rec.prove_trans_in(ctx, first, last).ok()?
        } else if let Term::App(f, x) = t {
            let fun = self.expand(f, budget, rec, depth - 1)?;
            let arg = self.expand(x, budget, rec, depth - 1)?;
            let proof = rec.prove_cong_app(fun, arg).ok()?;
            if self.reduce {
                let Term::Eq(_, _, rhs) = proof.statement().term() else {
                    return None;
                };
                if rhs.as_ref() != t {
                    if let Some(next) = self.top(rhs, budget, rec) {
                        return rec.prove_trans_in(ctx, proof, next).ok();
                    }
                }
            }
            proof
        } else {
            rec.prove_refl(&ctx.scoped_term(t).ok()?).ok()?
        };
        self.cache.insert(t.clone(), pf.clone());
        Some(pf)
    }

    fn step(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if self.reduce {
            if let Some(pf) = self.top(t, budget, rec) {
                return Some(pf);
            }
        }
        if let Some(pf) = self.local.direct(t, rec) {
            return Some(pf);
        }
        if !matches!(t, Term::App(..)) {
            return None;
        }
        let (head, args) = t.application_spine();
        let ctx = self.local.ctx;
        for p in &self.projected {
            let (op, inputs) = p.pattern.application_spine();
            if op != head || args.len() != inputs.len() {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; p.n];
            if !match_pattern(&p.pattern, t, p.n, 0, &mut slots) {
                continue;
            }
            let Some(values) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let goal = instantiate_many(&p.result, &values);
            let mut trial = rec.clone();
            let src = trial.use_hypothesis_in(ctx, p.index).ok()?;
            let Some(mut pf) =
                backchain::apply_with(ctx, src, p.steps, values.into_iter(), &mut trial, |g, r| {
                    self.local
                        .known(g, r)
                        .or_else(|| super::forward::negative(self.local, g, budget, r))
                })
            else {
                self.local.discard_cache();
                continue;
            };
            if pf.statement().term() != &goal {
                pf = backchain::project(ctx, pf, &goal, &mut trial)?;
            }
            *rec = trial;
            return Some(pf);
        }
        if !self.reduce && self.heads.contains(&(head.clone(), args.len())) {
            return self.local.apply(t, budget, rec, true);
        }
        None
    }
    fn top(
        &mut self,
        t: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let (head, args) = t.application_spine();
        if !self.heads.contains(&(head.clone(), args.len())) {
            return None;
        }
        self.local.apply(t, budget, rec, true)
    }
}
