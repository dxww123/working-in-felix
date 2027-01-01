//! Bound matching and the local complement index by the work paid per row.
//! Only leaves are themselves keys. Ordered containers never compare trees.
use super::*;
use crate::dag::children;
use felix_core::CoreType;
use std::collections::HashMap;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Head<'a, G: Ord> {
    Leaf(&'a CanonicalTerm<G>),
    Connective(u8, Option<&'a CoreType>),
}

fn head<G: Ord>(term: &CanonicalTerm<G>) -> Head<'_, G> {
    use CanonicalTerm::*;
    match term {
        Lam(ty, _) | Forall(ty, _) | Exists(ty, _) | Eq(ty, _, _) => {
            Head::Connective(term.tag(), Some(ty))
        }
        App(..) | And(..) | Or(..) | Imp(..) | Not(..) => Head::Connective(term.tag(), None),
        _ => Head::Leaf(term),
    }
}

pub(super) struct Row<'a> {
    budget: &'a mut BudgetTracker,
    credit: usize,
}
impl<'a> Row<'a> {
    pub(super) fn begin(budget: &'a mut BudgetTracker) -> Result<Self, IncompleteReason> {
        let mut row = Self { budget, credit: 0 };
        row.step()?;
        Ok(row)
    }
    const INDEX_BASE: usize = 4;
    pub(super) fn reserve_index(&mut self) {
        self.credit -= Self::INDEX_BASE;
    }
    pub(super) fn index(budget: &'a mut BudgetTracker) -> Self {
        Self {
            budget,
            credit: Self::INDEX_BASE,
        }
    }
    fn step(&mut self) -> Result<(), IncompleteReason> {
        self.budget
            .prepay(1, &mut self.credit)
            .then_some(())
            .ok_or(IncompleteReason::BudgetExhausted)
    }
    pub(super) fn same<G: Ord>(
        &mut self,
        a: &CanonicalTerm<G>,
        b: &CanonicalTerm<G>,
    ) -> Result<bool, IncompleteReason> {
        if std::ptr::eq(a, b) {
            return Ok(true);
        }
        if a.tag() != b.tag() {
            return Ok(false);
        }
        if let Head::Leaf(t) = head(a) {
            return Ok(t == b);
        }
        let mut todo = vec![(a, b)];
        let mut seen = crate::dag::visited();
        // Count a comparison once per distinct pair. Every expansion
        // schedules at most three children; repeated edges do not cause
        // new comparisons. Different sharing patterns remain comparable.
        while let Some((x, y)) = todo.pop() {
            if std::ptr::eq(x, y) || !seen.insert((std::ptr::from_ref(x), std::ptr::from_ref(y))) {
                continue;
            }
            self.step()?;
            if head(x) != head(y) {
                return Ok(false);
            }
            // A curried binary application is a single rigid match with
            // two arguments. Inspect only one additional spine edge here:
            // longer spines are charged in further bounded steps.
            use CanonicalTerm::App;
            if let (App(left, b), App(right, d)) = (x, y) {
                if let (App(f, a), App(g, c)) = (left.as_ref(), right.as_ref()) {
                    if !std::sync::Arc::ptr_eq(a, b) || !std::sync::Arc::ptr_eq(c, d) {
                        todo.push((b, d));
                    }
                    todo.push((a, c));
                    todo.push((f, g));
                    continue;
                }
            }
            todo.extend(children(x).rev().zip(children(y).rev()));
        }
        Ok(true)
    }

    pub(super) fn reversed<G: Ord>(
        &mut self,
        goal: &CanonicalTerm<G>,
        fact: &CanonicalTerm<G>,
    ) -> Result<bool, IncompleteReason> {
        if let (CanonicalTerm::Eq(t, a, b), CanonicalTerm::Eq(u, x, y)) = (goal, fact) {
            return Ok(t == u && self.same(a, y)? && self.same(b, x)?);
        }
        Ok(false)
    }
}

type Key<'a, G> = (Head<'a, G>, [Option<usize>; 2]);
type Node<G> = *const CanonicalTerm<G>;

/// Structural interning over one live hypothesis slice. A repeated subgraph
/// gets its ID by identity. Copies obtain the same ID by their typed edges.
pub(super) struct Complements<'a, G: Ord> {
    keys: BTreeMap<Key<'a, G>, usize>,
    ids: HashMap<Node<G>, usize>,
    seen: BTreeMap<usize, usize>,
    negatives: BTreeMap<usize, usize>,
    pub(super) pair: Option<(usize, usize)>,
}

impl<'a, G: Ord> Complements<'a, G> {
    pub(super) fn new() -> Self {
        Self {
            keys: BTreeMap::new(),
            ids: HashMap::new(),
            seen: BTreeMap::new(),
            negatives: BTreeMap::new(),
            pair: None,
        }
    }
    pub(super) fn insert(
        &mut self,
        row: &mut Row<'_>,
        ix: usize,
        fact: &'a CanonicalTerm<G>,
    ) -> Result<(), IncompleteReason> {
        let mut todo = vec![(fact, false)];
        while let Some((node, finish)) = todo.pop() {
            row.step()?;
            let address = std::ptr::from_ref(node);
            if self.ids.contains_key(&address) {
                continue;
            }
            if !finish && !matches!(head(node), Head::Leaf(_)) {
                todo.push((node, true));
                todo.extend(children(node).map(|c| (c, false)));
                continue;
            }
            let mut edges = children(node).map(|child| self.ids[&std::ptr::from_ref(child)]);
            let key = (head(node), [edges.next(), edges.next()]);
            let next = self.keys.len();
            self.ids
                .insert(address, *self.keys.entry(key).or_insert(next));
        }
        let id = self.ids[&std::ptr::from_ref(fact)];
        if let Some(&neg) = self.negatives.get(&id) {
            self.pair = Some(self.pair.map_or((neg, ix), |old| old.min((neg, ix))));
        }
        if let CanonicalTerm::Not(inner) = fact {
            let inner = self.ids[&std::ptr::from_ref(inner.as_ref())];
            if let Some(&pos) = self.seen.get(&inner) {
                self.pair.get_or_insert((ix, pos));
            }
            self.negatives.entry(inner).or_insert(ix);
        }
        self.seen.entry(id).or_insert(ix);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SolverBudget;
    use std::sync::Arc;

    type Term = CanonicalTerm<u32>;

    fn binary(a: Arc<Term>, b: Arc<Term>) -> Term {
        Term::App(Term::App(Term::Global(1).into(), a).into(), b)
    }

    #[test]
    fn curried_spine_checks_both_arguments_under_different_sharing() {
        let arg = Arc::new(Term::Global(2));
        let both = binary(arg.clone(), arg.clone());
        let copies = binary(Term::Global(2).into(), Term::Global(2).into());
        let first = binary(Term::Global(3).into(), arg.clone());
        let second = binary(arg, Term::Global(3).into());
        let mut meter = BudgetTracker::new(SolverBudget::default());
        let mut row = Row::begin(&mut meter).unwrap();
        assert!(row.same(&both, &copies).unwrap());
        for different in [first, second] {
            assert!(!row.same(&both, &different).unwrap());
            assert!(!row.same(&different, &both).unwrap());
        }
    }

    #[test]
    fn sharing_does_not_bypass_work_or_unfold_a_large_tree() {
        fn nest() -> Arc<Term> {
            let mut value = Arc::new(Term::Global(2));
            for _ in 0..256 {
                value = Arc::new(binary(value.clone(), value));
            }
            value
        }
        let (a, b) = (nest(), nest());
        let mut meter = BudgetTracker::new(SolverBudget {
            max_work: 1,
            ..SolverBudget::default()
        });
        assert_eq!(
            Row::begin(&mut meter).unwrap().same(&a, &b),
            Err(IncompleteReason::BudgetExhausted)
        );
        let mut meter = BudgetTracker::new(SolverBudget {
            max_work: 17,
            ..SolverBudget::default()
        });
        assert!(Row::begin(&mut meter).unwrap().same(&a, &b).unwrap());
    }
}
