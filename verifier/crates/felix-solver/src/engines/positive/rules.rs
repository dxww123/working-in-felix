//! Index equivalences once per search by predicate and the outermost
//! constructor of the final argument. A quantified variable matches any
//! constructor. Keep source order within and across both posting lists.
use super::{BudgetTracker, CoreType, Term};
use crate::SolverProblem;
use std::collections::BTreeMap;

type Key<G> = (Term<G>, Option<Term<G>>);
pub(super) struct Rules<G> {
    predicates: BTreeMap<Key<G>, Vec<usize>>,
    pub(super) equalities: Vec<usize>,
}

fn head<G>(mut term: &Term<G>) -> &Term<G> {
    while let Term::App(f, _) = term {
        term = f;
    }
    term
}
fn key<G: Clone>(term: &Term<G>) -> Option<Key<G>> {
    let Term::App(f, x) = term else {
        return None;
    };
    let arg = head(x);
    Some((
        head(f).clone(),
        (!matches!(arg, Term::Bound(_))).then(|| arg.clone()),
    ))
}

pub(super) fn pattern<G>(mut term: &Term<G>) -> Option<(usize, &Term<G>)> {
    let mut n = 0;
    while let Term::Forall(CoreType::Set, b) = term {
        term = b;
        n += 1;
    }
    if n > 12 {
        return None;
    }
    while let Term::Imp(_, b) = term {
        term = b;
    }
    match term {
        Term::Eq(CoreType::Prop, l, _) => Some((n, l)),
        _ => None,
    }
}

impl<G: Clone + Ord> Rules<G> {
    pub(super) fn index(problem: &SolverProblem<'_, G>, budget: &mut BudgetTracker) -> Self {
        let mut map = BTreeMap::new();
        let mut equalities = Vec::new();
        for (i, p) in problem.premises.iter().enumerate() {
            if !budget.consume_work(1) {
                break;
            }
            let Some(k) = pattern(p.fact.term()).and_then(|(_, l)| key(l)) else {
                if super::guarded::schema(p.fact.term()).is_some() {
                    equalities.push(i);
                }
                continue;
            };
            map.entry(k).or_insert_with(Vec::new).push(i);
        }
        Self {
            predicates: map,
            equalities,
        }
    }
    pub(super) fn candidates(&self, term: &Term<G>) -> Vec<usize> {
        let Some(k) = key(term) else {
            return vec![];
        };
        let mut xs = self.predicates.get(&k).cloned().unwrap_or_default();
        if k.1.is_some() {
            if let Some(general) = self.predicates.get(&(k.0, None)) {
                xs.extend(general);
                xs.sort_unstable();
            }
        }
        xs
    }
}
