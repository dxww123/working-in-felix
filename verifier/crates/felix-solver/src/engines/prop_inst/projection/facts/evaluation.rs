//! Evaluate paired, guarded applications at a common argument. Saturate
//! one layer of unary contracts on just the operands of this goal. Keep
//! proof origins in the existing fact pool so unused inputs stay unused.
use super::*;
pub(in super::super) mod pointwise;

pub(in super::super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    let Term::Forall(CoreType::Set, body) = problem.goal.term() else {
        return false;
    };
    let Term::Imp(_, tail) = body.as_ref() else {
        return false;
    };
    let Some(parts) = backchain::conjuncts(tail) else {
        return false;
    };
    if !parts.iter().all(|part|matches!(part,Term::Eq(CoreType::Set,a,b)
        if matches!((a.as_ref(),b.as_ref()),(Term::App(_,x),Term::App(_,y)) if x==y && **x==Term::Bound(0)))){return false;}
    problem.premises.iter().take(MAX_RULES).any(|p|{
        let (n,steps,end)=conclusion(p.fact.term());
        let Term::Eq(CoreType::Set,a,b)=end else{return false;};
        n>0 && steps>n && matches!((a.as_ref(),b.as_ref()),(Term::App(_,x),Term::App(_,y)) if matches!(x.as_ref(),Term::Bound(_)) && matches!(y.as_ref(),Term::App(..)))
    })
}

pub(in super::super) fn derive<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let Term::Forall(ty, body) = problem.goal.term() else {
        return None;
    };
    let Term::Imp(guard, tail) = body.as_ref() else {
        return None;
    };
    let child = problem.ctx.extend_binder(ty.clone());
    let hyp = child.scoped_term(guard).ok()?;
    let ctx = child.extend_hypothesis(hyp.clone());
    let mut local = Local::new(&ctx, budget)?;
    local.add_contracts(tail, guard, budget, rec, false)?;
    let pf = local.compare(tail, budget, rec, MAX_DEPTH)?;
    let imp = rec.prove_imp_intro(hyp, pf).ok()?;
    rec.prove_forall_intro_in(problem.ctx, ty.clone(), imp).ok()
}

fn mentions<G: Eq>(t: &Term<G>, x: &Term<G>, depth: usize) -> bool {
    depth > 0
        && (t == x
            || match t {
                Term::App(a, b) | Term::Eq(_, a, b) | Term::And(a, b) => {
                    mentions(a, x, depth - 1) || mentions(b, x, depth - 1)
                }
                _ => false,
            })
}

impl<G: Clone + Ord> Local<'_, G> {
    pub(in super::super) fn contracts(
        &mut self,
        goal: &Term<G>,
        guard: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &ProofReconstructor<'_, G>,
    ) -> Option<()> {
        self.add_contracts(goal, guard, budget, rec, true)
    }

    /// The fallback for a single equation may unfold operand names.
    /// For paired evaluation, retain only operands visible in the goal
    /// so intermediate facts cannot displace its direct typing evidence.
    fn add_contracts(
        &mut self,
        goal: &Term<G>,
        guard: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &ProofReconstructor<'_, G>,
        expand_names: bool,
    ) -> Option<()> {
        let mut inputs = Vec::new();
        for (id, f) in self.pool.facts.iter().enumerate() {
            let Term::App(..) = &f.term else {
                continue;
            };
            if !budget.consume_work(1) {
                return None;
            }
            let (head, args) = f.term.application_spine();
            if args.first().is_some_and(|arg| {
                matches!(arg, Term::Bound(_) | Term::Global(_))
                    && (mentions(goal, arg, MAX_DEPTH)
                        || expand_names && self.ctx.hypotheses().iter().take(MAX_DEPTH).any(|h| {
                            matches!(h.term(),Term::Eq(CoreType::Set,x,value) if mentions(goal,x,MAX_DEPTH) && mentions(value,arg,MAX_DEPTH))
                        }))
            }) {
                inputs.push((id, head.clone()));
            }
        }
        self.apply_contracts(inputs, Some(guard), budget, rec)
    }

    pub(in super::super) fn contract_inputs(
        &mut self,
        args: &[Term<G>],
        budget: &mut BudgetTracker,
        rec: &ProofReconstructor<'_, G>,
    ) -> Option<()> {
        self.contract_inputs_from(0, args, budget, rec)
    }

    pub(super) fn contract_inputs_from(
        &mut self,
        start: usize,
        args: &[Term<G>],
        budget: &mut BudgetTracker,
        rec: &ProofReconstructor<'_, G>,
    ) -> Option<()> {
        let mut inputs = vec![];
        for (id, f) in self.pool.facts.iter().enumerate().skip(start) {
            if !matches!(f.term, Term::App(..)) {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let (head, xs) = f.term.application_spine();
            if xs.first().is_some_and(|x| args.contains(x)) {
                inputs.push((id, head.clone()));
            }
        }
        self.apply_contracts(inputs, None, budget, rec)
    }

    pub(super) fn apply_contracts(
        &mut self,
        inputs: Vec<(usize, Term<G>)>,
        guard: Option<&Term<G>>,
        budget: &mut BudgetTracker,
        rec: &ProofReconstructor<'_, G>,
    ) -> Option<()> {
        let before = self.pool.facts.len();
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let mut body = p.fact.term();
            let mut n = 0;
            while let Term::Forall(CoreType::Set, b) = body {
                n += 1;
                body = b;
            }
            if n == 0 || n > MAX_DEPTH {
                continue;
            }
            let (Term::Imp(input, out) | Term::Eq(CoreType::Prop, input, out)) = body else {
                continue;
            };
            if !matches!(input.as_ref(), Term::App(..)) {
                continue;
            }
            let op = input.application_spine().0;
            for (id, head) in &inputs {
                if op != head {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut slots = vec![None; n];
                if !match_pattern(input, &self.pool.facts[*id].term, n, 0, &mut slots) {
                    continue;
                }
                if let Term::Imp(extra, _) = out.as_ref() {
                    let Some(guard) = guard else {
                        continue;
                    };
                    if !match_pattern(extra, guard, n, 0, &mut slots) {
                        continue;
                    }
                }
                let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let source = self
                    .pool
                    .insert(p.fact.term().clone(), FactOrigin::Premise(i))?;
                let applied = self.pool.insert(
                    instantiate_many(body, &args),
                    FactOrigin::ForallElim(source, args.clone()),
                )?;
                let origin = if matches!(body, Term::Imp(..)) {
                    FactOrigin::ImpElim(applied, *id)
                } else {
                    FactOrigin::IffMp(applied, *id)
                };
                let result = instantiate_many(out, &args);
                let first = self.pool.insert(result.clone(), origin)?;
                if let Term::Imp(_, value) = &result {
                    let second = self.pool.find(guard?)?;
                    self.pool
                        .insert(value.as_ref().clone(), FactOrigin::ImpElim(first, second))?;
                }
            }
        }
        let mut id = before;
        while id < self.pool.facts.len() {
            if !budget.consume_work(1) {
                return None;
            }
            match &self.pool.facts[id].term.clone() {
                Term::And(a, b) => {
                    self.pool
                        .insert(a.as_ref().clone(), FactOrigin::AndLeft(id))?;
                    self.pool
                        .insert(b.as_ref().clone(), FactOrigin::AndRight(id))?;
                }
                Term::Eq(CoreType::Set, a, b) if a != b => {
                    for (x, y, rev) in [(a, b, false), (b, a, true)] {
                        self.equations.entry(x.as_ref().clone()).or_default().push((
                            y.as_ref().clone(),
                            id,
                            rev,
                        ));
                    }
                }
                _ => {}
            }
            id += 1;
        }
        Some(())
    }

    fn compare(
        &mut self,
        term: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !budget.consume_work(1) {
            return None;
        }
        if let Term::And(a, b) = term {
            let l = self.compare(a, budget, rec, depth - 1)?;
            let r = self.compare(b, budget, rec, depth - 1)?;
            return rec.prove_and_intro(l, r).ok();
        }
        let Term::Eq(CoreType::Set, a, b) = term else {
            return None;
        };
        let l = self.evaluate(a, budget, rec)?;
        let r = self.evaluate(b, budget, rec)?;
        let (Term::Eq(_, _, x), Term::Eq(_, _, y)) = (l.statement().term(), r.statement().term())
        else {
            return None;
        };
        let mid = Term::Eq(CoreType::Set, x.clone(), y.clone());
        let eq = self.guard(&mid, budget, rec, 4)?;
        let left = rec.prove_trans_in(self.ctx, l, eq).ok()?;
        let rev = rec.prove_symm_in(self.ctx, r).ok()?;
        rec.prove_trans_in(self.ctx, left, rev).ok()
    }

    fn evaluate(
        &mut self,
        term: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, end) = conclusion(p.fact.term());
            let Term::Eq(CoreType::Set, lhs, _) = end else {
                continue;
            };
            if n > MAX_DEPTH || steps > 2 * MAX_DEPTH {
                continue;
            }
            if !budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; n];
            if !match_pattern(lhs, term, n, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = rec.clone();
            let rule = trial.use_premise_in(self.ctx, i).ok()?;
            if let Some(pf) = backchain::apply_with(
                self.ctx,
                rule,
                steps,
                args.into_iter(),
                &mut trial,
                |g, r| self.known(g, r).or_else(|| self.joined(g, budget, r)),
            ) {
                *rec = trial;
                return Some(pf);
            }
            self.discard_cache();
        }
        None
    }

    /// If a rule has a paired guard, obtain the intermediate parameter
    /// from a matching left conjunct and prove both sides independently.
    fn joined(
        &mut self,
        goal: &Term<G>,
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if !matches!(goal, Term::App(..)) {
            return None;
        }
        for (i, p) in rec.premises().iter().take(MAX_RULES).enumerate() {
            let (n, steps, out) = conclusion(p.fact.term());
            if n > MAX_DEPTH || steps != n + 1 || !matches!(out, Term::App(..)) {
                continue;
            }
            let mut input = p.fact.term();
            while let Term::Forall(_, b) = input {
                input = b;
            }
            let Term::Imp(and, _) = input else {
                continue;
            };
            let Term::And(left, _) = and.as_ref() else {
                continue;
            };
            let mut slots = vec![None; n];
            if !match_pattern(out, goal, n, 0, &mut slots) {
                continue;
            }
            let head = left.application_spine().0;
            for id in 0..self.pool.facts.len() {
                let f = &self.pool.facts[id].term;
                if !matches!(f, Term::App(..)) || f.application_spine().0 != head {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut next = slots.clone();
                if !match_pattern(left, f, n, 0, &mut next) {
                    continue;
                }
                let Some(args) = next.into_iter().collect::<Option<Vec<_>>>() else {
                    continue;
                };
                let mut trial = rec.clone();
                let rule = trial.use_premise_in(self.ctx, i).ok()?;
                if let Some(pf) = backchain::apply_with(
                    self.ctx,
                    rule,
                    steps,
                    args.into_iter(),
                    &mut trial,
                    |g, r| self.guard(g, budget, r, 2),
                ) {
                    *rec = trial;
                    return Some(pf);
                }
                self.discard_cache();
            }
        }
        None
    }
}
