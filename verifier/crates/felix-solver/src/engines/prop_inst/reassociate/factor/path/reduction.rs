//! Optional simplifying equations for a permutable operation. Search
//! records only syntactic candidates. The selected edges must replay all
//! premises, including closure conditions on intermediate operands.
use super::*;
pub(super) struct Reduction<'a, G> {
    local: Option<usize>,
    count: usize,
    steps: usize,
    lhs: &'a Term<G>,
    rhs: &'a Term<G>,
}

impl<'a, G: Clone + Ord> Reduction<'a, G> {
    pub(super) fn collect(problem: &'a SolverProblem<'_, G>, op: &Operation<'_, G>) -> Vec<Self> {
        let mut rules: Vec<_> = problem
            .premises
            .iter()
            .filter_map(|p| Self::parse(p.fact.term(), op, None))
            .take(MAX_FACTORS)
            .collect();
        if !rules.iter().any(|r| op.split(r.lhs).is_some()) {
            return Vec::new();
        }
        rules.extend(
            problem
                .ctx
                .hypotheses()
                .iter()
                .enumerate()
                .filter_map(|(ix, h)| Self::parse(h.term(), op, Some(ix)))
                .take(MAX_FACTORS),
        );
        rules
    }

    fn parse(mut t: &'a Term<G>, op: &Operation<'_, G>, local: Option<usize>) -> Option<Self> {
        let mut count = 0;
        let mut steps = 0;
        while let Term::Forall(_, body) | Term::Imp(_, body) = t {
            count += usize::from(matches!(t, Term::Forall(..)));
            steps += 1;
            t = body;
            if steps > 2 * MAX_FACTORS {
                return None;
            }
        }
        let Term::Eq(CoreType::Set, l, r) = t else {
            return None;
        };
        let Term::App(_, arg) = l.as_ref() else {
            return None;
        };
        if count == 0 {
            return None;
        }
        // A contraction consumes an operation. A unary operation may
        // distribute over it. Local evaluations can expose new operands.
        let contraction = op.split(l).is_some()
            && matches!(
                r.as_ref(),
                Term::Bound(_) | Term::Global(_) | Term::Intrinsic(_)
            );
        let expansion = op.split(r).is_some() && (local.is_some() || op.split(arg).is_some());
        (contraction || expansion).then_some(Self {
            local,
            count,
            steps,
            lhs: l,
            rhs: r,
        })
    }

    pub(super) fn distributes(&self, t: &Term<G>, op: &Operation<'_, G>) -> bool {
        matches!((self.lhs,t),(Term::App(f,x),Term::App(g,_)) if f==g&&op.split(x).is_some())
    }

    fn bindings(&self, t: &Term<G>) -> Option<Vec<Term<G>>> {
        let mut slots = vec![None; self.count];
        if !match_pattern(self.lhs, t, self.count, 0, &mut slots) {
            return None;
        }
        slots.into_iter().collect()
    }

    pub(super) fn next(&self, t: &Term<G>) -> Option<Term<G>> {
        let args = self.bindings(t)?;
        let next = instantiate_many(self.rhs, &args);
        (prop_term_size_bounded(&next, 256) < 256).then_some(next)
    }

    pub(super) fn local_proof(
        &self,
        ctx: &ProofContext<G>,
        a: &Term<G>,
        b: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let i = self.local?;
        for (from, to, flip) in [(a, b, false), (b, a, true)] {
            let Some(args) = self.bindings(from) else {
                continue;
            };
            if &instantiate_many(self.rhs, &args) != to {
                continue;
            }
            let mut trial = rec.clone();
            let source = trial.use_hypothesis_in(ctx, i).ok()?;
            let mut proof = backchain::apply(
                ctx,
                source,
                self.steps,
                args.into_iter(),
                budget,
                &mut trial,
                8,
            )?;
            if flip {
                proof = trial.prove_symm_in(ctx, proof).ok()?;
            }
            *rec = trial;
            return Some(proof);
        }
        None
    }
}
