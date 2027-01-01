//! Guarded equalities, such as the uniqueness of a function value. Bind
//! result variables from the equality goal first, then join a guard atom
//! with an existing fact. Prove all instantiated guards in the same scope.
use super::*;

pub(super) fn schema<G>(mut t: &Term<G>) -> Option<(usize, &Term<G>, &Term<G>)> {
    let mut n = 0;
    while let Term::Forall(CoreType::Set, b) = t {
        n += 1;
        t = b;
        if n > 12 {
            return None;
        }
    }
    let guard = t;
    while let Term::Imp(_, b) = t {
        t = b;
    }
    if !matches!(guard, Term::Imp(..)) {
        return None;
    }
    let Term::Eq(CoreType::Set, a, b) = t else {
        return None;
    };
    match (a.as_ref(), b.as_ref()) {
        (Term::Bound(i), Term::Bound(j)) if i != j && *i < n && *j < n => Some((n, guard, t)),
        _ => None,
    }
}

fn instances<G: Clone + Ord>(
    rule: &Term<G>,
    facts: &Facts<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
) -> Vec<Vec<Option<Term<G>>>> {
    let mut out = Vec::new();
    let Some((n, guard, eq)) = schema(rule) else {
        return out;
    };
    let mut slots = vec![None; n];
    if !match_pattern(eq, goal, n, 0, &mut slots) {
        return out;
    }
    if slots.iter().all(Option::is_some) {
        return vec![slots];
    }
    let mut stack = vec![guard];
    while let Some(pattern) = stack.pop() {
        if !budget.consume_work(1) {
            break;
        }
        match pattern {
            Term::And(a, b) | Term::Imp(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            Term::App(..) => {
                for term in facts.keys().filter(|t| matches!(t, Term::App(..))) {
                    if !budget.consume_work(1) {
                        return out;
                    }
                    let mut args = slots.clone();
                    if match_pattern(pattern, term, n, 0, &mut args)
                        && args.iter().all(Option::is_some)
                        && !out.contains(&args)
                    {
                        out.push(args);
                        if out.len() >= MAX_OPEN {
                            return out;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

impl<G: Clone + Ord> Search<'_, '_, G> {
    pub(super) fn guarded_equality(
        &mut self,
        ctx: &Context<G>,
        facts: &Facts<G>,
        goal: &Term<G>,
        opened: usize,
        depth: usize,
    ) -> Option<Proof<G>> {
        for ix in self.rules.equalities.clone() {
            let matches = instances(
                self.rec.premises()[ix].fact.term(),
                facts,
                goal,
                self.budget,
            );
            for args in matches {
                let saved = self.rec.clone();
                let proof = (|| {
                    let mut pf = self.instantiate(ctx, ix, args)?;
                    while let Term::Imp(guard, _) = pf.statement().term() {
                        let guard = self.build(ctx, facts, guard, opened, depth + 1)?;
                        pf = self.rec.prove_imp_elim(pf, guard).ok()?;
                    }
                    (pf.statement().term() == goal).then_some(pf)
                })();
                if proof.is_some() {
                    return proof;
                }
                *self.rec = saved;
            }
        }
        None
    }
}
