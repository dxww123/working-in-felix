//! Fill a conjunction from guarded rules in a common alias context.
//! Parameters not fixed by the conclusion may be supplied by a local
//! premise. A guard can also be a projection of an equivalence's output.
use super::*;

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    let Term::And(a, b) = problem.goal.term() else {
        return false;
    };
    if !matches!(b.as_ref(), Term::Eq(CoreType::Set, ..) | Term::App(..)) {
        return false;
    }
    if !matches!(
        a.as_ref(),
        Term::And(..) | Term::Eq(CoreType::Set, ..) | Term::App(..)
    ) {
        return false;
    }
    problem.premises.iter().any(|p| {
        let (n, steps, end) = conclusion(p.fact.term());
        n > 0
            && steps > n
            && match (b.as_ref(), end) {
                (Term::Eq(CoreType::Set, ..), Term::Eq(CoreType::Set, ..)) => true,
                (Term::App(..), Term::App(..)) => {
                    b.application_spine().0 == end.application_spine().0
                }
                _ => false,
            }
    })
}

pub(super) fn atoms<G>(ctx: &ProofContext<G>) -> Vec<&Term<G>>
where
    G: Clone + Ord,
{
    let mut atoms = Vec::new();
    let mut pending: Vec<_> = ctx.hypotheses().iter().rev().map(|h| h.term()).collect();
    while let Some(h) = pending.pop() {
        if atoms.len() >= MAX_POOL_FACTS {
            break;
        }
        if let Some((_, a, b)) = extract_conj(h) {
            pending.extend([b, a]);
        } else {
            atoms.push(h);
        }
    }
    atoms
}

pub(super) fn prove<G: Clone + Ord>(
    local: &mut Local<'_, G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let facts = atoms(local.ctx);
    let mut search = Joint {
        local,
        facts,
        budget,
        rec,
    };
    search.build(goal, MAX_DEPTH)
}

struct Joint<'a, 'ctx, 'p, G> {
    local: &'a mut Local<'ctx, G>,
    facts: Vec<&'ctx Term<G>>,
    budget: &'a mut BudgetTracker,
    rec: &'a mut ProofReconstructor<'p, G>,
}
impl<G: Clone + Ord> Joint<'_, '_, '_, G> {
    fn build(&mut self, t: &Term<G>, depth: usize) -> Option<BuiltProof<G>> {
        if depth == 0 || !self.budget.consume_work(1) {
            return None;
        }
        if let Term::And(a, b) = t {
            let l = self.build(a, depth - 1)?;
            let r = self.build(b, depth - 1)?;
            return self.rec.prove_and_intro(l, r).ok();
        }
        if let Some(p) = self.local.known(t, self.rec) {
            return Some(p);
        }
        for (i, p) in self.rec.premises().iter().enumerate().take(MAX_RULES) {
            let (n, steps, end) = conclusion(p.fact.term());
            if n > MAX_DEPTH || steps > MAX_DEPTH * 2 {
                continue;
            }
            let mut slots = vec![None; n];
            let prefixes = match (end, t) {
                (Term::App(..), Term::App(..))
                    if self.local.matches(end, t, &mut slots, MAX_DEPTH) =>
                {
                    Some(None)
                }
                (Term::Eq(CoreType::Set, a, b), Term::Eq(CoreType::Set, x, y)) => {
                    self.align(a, b, x, y, &mut slots).map(Some)
                }
                _ => None,
            };
            let Some(prefix) = prefixes else { continue };
            let (_, first) = strip_foralls(p.fact.term());
            if slots.iter().any(Option::is_none) && !self.complete(first, &mut slots) {
                continue;
            }
            if !self.budget.consume_work(steps) {
                return None;
            }
            let args = slots.into_iter().flatten().collect::<Vec<_>>();
            let mut trial = self.rec.clone();
            let source = trial.use_premise_in(self.local.ctx, i).ok()?;
            let Some(pf) = backchain::apply_with(
                self.local.ctx,
                source,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| self.guard(g, r),
            ) else {
                self.local.discard_cache();
                continue;
            };
            let proof = self.convert(t, pf, prefix, &mut trial)?;
            *self.rec = trial;
            return Some(proof);
        }
        None
    }

    fn align(
        &self,
        a: &Term<G>,
        b: &Term<G>,
        x: &Term<G>,
        y: &Term<G>,
        slots: &mut [Option<Term<G>>],
    ) -> Option<Term<G>> {
        let mut candidates = vec![x];
        for h in &self.facts {
            if let Term::Eq(CoreType::Set, l, r) = h {
                if l.as_ref() == x {
                    candidates.push(r);
                }
                if r.as_ref() == x {
                    candidates.push(l);
                }
            }
        }
        for value in candidates {
            slots.fill(None);
            if self.local.matches(a, value, slots, MAX_DEPTH)
                && self.local.matches(b, y, slots, MAX_DEPTH)
            {
                return Some(value.clone());
            }
        }
        None
    }

    fn complete(&mut self, mut rule: &Term<G>, slots: &mut [Option<Term<G>>]) -> bool {
        while let Term::Imp(guard, body) = rule {
            for &fact in &self.facts {
                if std::mem::discriminant(guard.as_ref()) != std::mem::discriminant(fact) {
                    continue;
                }
                if !self.budget.consume_work(1) {
                    return false;
                }
                let mut trial = slots.to_vec();
                if match_pattern(guard, fact, slots.len(), 0, &mut trial)
                    && trial.iter().all(Option::is_some)
                {
                    slots.clone_from_slice(&trial);
                    return true;
                }
            }
            rule = body;
        }
        false
    }

    fn guard(&mut self, g: &Term<G>, rec: &mut ProofReconstructor<'_, G>) -> Option<BuiltProof<G>> {
        if let Some(p) = self.local.known(g, rec) {
            return Some(p);
        }
        let ctx = self.local.ctx;
        for (i, p) in rec.premises().iter().enumerate().take(MAX_RULES) {
            let (n, steps, tail) = conclusion(p.fact.term());
            let Term::Eq(CoreType::Prop, l, r) = tail else {
                continue;
            };
            if n > MAX_DEPTH || extract_conj(r).is_none() {
                continue;
            }
            for &fact in &self.facts {
                if !matches!(fact, Term::App(..)) {
                    continue;
                }
                if !self.budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(l, fact, n, 0, &mut slots) {
                    continue;
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                if !backchain::contains_conjunct(&instantiate_many(r, &args), g, MAX_DEPTH) {
                    continue;
                }
                let source = rec.use_premise_in(ctx, i).ok()?;
                let lemma =
                    backchain::apply_with(ctx, source, steps, args.into_iter(), rec, |h, r| {
                        self.local.known(h, r)
                    })?;
                let known = self.local.known(fact, rec)?;
                let package = rec.prove_eq_mp(lemma, known).ok()?;
                return backchain::project(ctx, package, g, rec);
            }
        }
        None
    }

    fn convert(
        &mut self,
        t: &Term<G>,
        pf: BuiltProof<G>,
        prefix: Option<Term<G>>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let ctx = self.local.ctx;
        if let (Some(prefix), Term::Eq(_, x, y), Term::Eq(_, a, b)) =
            (prefix, t, pf.statement().term())
        {
            let mut first = self.local.congruence(&prefix, a, rec)?;
            if &prefix != x.as_ref() {
                let lhs = self.local.congruence(x, &prefix, rec)?;
                first = rec.prove_trans_in(ctx, lhs, first).ok()?;
            }
            let last = self.local.congruence(b, y, rec)?;
            let step = rec.prove_trans_in(ctx, first, pf).ok()?;
            return rec.prove_trans_in(ctx, step, last).ok();
        }
        let eq = self.local.congruence(pf.statement().term(), t, rec)?;
        rec.prove_eq_mp(eq, pf).ok()
    }
}
