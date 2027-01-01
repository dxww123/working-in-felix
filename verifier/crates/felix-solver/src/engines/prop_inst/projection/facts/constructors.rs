//! Apply a preservation theorem to a named constructor. A local name may
//! have several equal constructor expressions. Try each eligible definition
//! without adding new equations or assigning a meaning to the constructor.
use super::*;
use Term::{And, App, Eq, Forall, Imp};

pub(in super::super) fn relevant<G: Clone + Ord>(p: &SolverProblem<'_, G>) -> bool {
    let And(a, b) = p.goal.term() else {
        return false;
    };
    let (head, args) = a.application_spine();
    if head != b.application_spine().0 || args.is_empty() {
        return false;
    }
    if p.premises.len() > MAX_RULES {
        // On a large input, require a name at the same position in
        // both relations. The subsequent linear scan is fully charged.
        return args
            .iter()
            .zip(b.application_spine().1)
            .any(|(x, y)| matches!((x, y), (Term::Bound(_), Term::Bound(_))));
    }
    p.premises.iter().any(|pr| applicable(pr.fact.term(), head))
}

fn applicable<G: Clone + Ord>(rule: &Term<G>, head: &Term<G>) -> bool {
    let (n, steps, t) = conclusion(rule);
    if n == 0 || steps <= n || steps > 2 * MAX_DEPTH || t.application_spine().0 != head {
        return false;
    }
    let mut body = rule;
    while let Forall(_, b) = body {
        body = b;
    }
    matches!(body,Imp(g,_) if g.application_spine().0==head)
        && t.application_spine().1.iter().any(|v| matches!(v, App(..)))
}

pub(in super::super) fn derive<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let And(a, b) = p.goal.term() else {
        return None;
    };
    // Leave the remainder for other passes if even inspecting each
    // potential source once cannot fit in this attempt's work slice.
    if p.premises.len().saturating_add(p.ctx.hypotheses().len()) > budget.remaining_work() {
        return None;
    }
    let (head, _) = a.application_spine();
    let mut heads = std::collections::BTreeSet::new();
    let mut symbols = std::collections::BTreeSet::new();
    let mut candidates = Vec::new();
    for (i, pr) in p.premises.iter().enumerate() {
        if !budget.consume_work(1) {
            return None;
        }
        if !applicable(pr.fact.term(), head) {
            continue;
        }
        candidates.push(i);
        let mut t = pr.fact.term();
        while let Forall(_, b) = t {
            t = b;
        }
        while let Imp(g, b) = t {
            if let App(..) = g.as_ref() {
                heads.insert(g.application_spine().0);
            }
            t = b;
        }
        let mut stack = vec![pr.fact.term()];
        while let Some(part) = stack.pop() {
            if !budget.consume_work(1) {
                return None;
            }
            match part {
                Forall(_, b) => stack.push(b),
                Imp(a, b) | And(a, b) | App(a, b) | Eq(_, a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                Term::Global(_) | Term::Intrinsic(_) => {
                    symbols.insert(part);
                }
                _ => {}
            }
        }
        if candidates.len() >= MAX_RULES {
            break;
        }
    }
    if candidates.is_empty() {
        return None;
    }
    let mut pool = FactPool::new();
    for (i, hyp) in p.ctx.hypotheses().iter().enumerate() {
        if !budget.consume_work(1) {
            return None;
        }
        if backchain::conjuncts(hyp.term()).is_some_and(|parts| {
            parts.iter().any(|t| {
                matches!(t, Eq(CoreType::Set,l,r) if symbols.contains(l.application_spine().0)||symbols.contains(r.application_spine().0))
                    || matches!(t, App(..)) && heads.contains(&t.application_spine().0)
            })
        }) {
            pool.insert(hyp.term().clone(), FactOrigin::Hyp(i))?;
        }
    }
    let mut local = Local::from_pool(p.ctx, budget, false, pool)?;
    let l = local.constructed(a, &candidates, budget, rec)?;
    let r = local.constructed(b, &candidates, budget, rec)?;
    rec.prove_and_intro(l, r).ok()
}

impl<G: Clone + Ord> Local<'_, G> {
    fn constructed(
        &mut self,
        goal: &Term<G>,
        candidates: &[usize],
        budget: &mut BudgetTracker,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.known(goal, rec) {
            return Some(pf);
        }
        let (head, args) = goal.application_spine();
        for &i in candidates {
            let p = &rec.premises()[i];
            let (n, steps, out) = conclusion(p.fact.term());
            let (op, patterns) = out.application_spine();
            if head != op || args.len() != patterns.len() || n > MAX_DEPTH || steps > 2 * MAX_DEPTH
            {
                continue;
            }
            for (pos, pattern) in patterns.iter().enumerate() {
                if !matches!(pattern, App(..)) {
                    continue;
                }
                let Some(defs) = self.equations.get(args[pos]).cloned() else {
                    continue;
                };
                for (value, _, _) in defs {
                    if !budget.consume_work(1) {
                        return None;
                    }
                    let mut slots = vec![None; n];
                    if !patterns.iter().enumerate().all(|(j, p)| {
                        match_pattern(p, if j == pos { &value } else { args[j] }, n, 0, &mut slots)
                    }) {
                        continue;
                    }
                    let Some(xs) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                        continue;
                    };
                    if !budget.consume_work(steps) {
                        return None;
                    }
                    let mut trial = rec.clone();
                    let rule = trial.use_premise_in(self.ctx, i).ok()?;
                    let Some(pf) = backchain::apply_with(
                        self.ctx,
                        rule,
                        steps,
                        xs.into_iter(),
                        &mut trial,
                        |g, r| self.known(g, r),
                    ) else {
                        self.discard_cache();
                        continue;
                    };
                    let eq = self.congruence(pf.statement().term(), goal, &mut trial)?;
                    let target = trial.prove_eq_mp(eq, pf).ok()?;
                    *rec = trial;
                    return Some(target);
                }
            }
        }
        None
    }
}
