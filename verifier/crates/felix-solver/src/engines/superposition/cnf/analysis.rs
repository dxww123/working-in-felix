//! Structural information independent of the polarity and binder environment.
//! The keys identify live nodes of one input DAG. Clear the map before touching
//! the next formula (a shifted premise can occupy the same stack address).
use super::{CanonicalTerm as Term, CoreType, Work, MAX_CLAUSES_PER_FORMULA};
use std::collections::HashMap;
use std::ptr;

#[derive(Clone, Copy)]
pub(super) struct Shape {
    // [negative, positive]. No policy asks for the exact value beyond 32.
    clauses: [u8; 2],
    pub(super) quantified: bool,
    pub(super) non_set_quantifier: bool,
    pub(super) lambda: bool,
    pub(super) iff_depth: u8,
    // A shared subterm can still cost its *expanded* size in a template.
    pub(super) size: usize,
}

impl Shape {
    const ATOM: Self = Self {
        clauses: [1; 2],
        quantified: false,
        non_set_quantifier: false,
        lambda: false,
        iff_depth: 0,
        size: 1,
    };

    pub(super) fn count(self, positive: bool) -> usize {
        self.clauses[usize::from(positive)] as usize
    }

    fn unary<G>(term: &Term<G>, child: Self) -> Self {
        let mut shape = child;
        shape.size = child.size.saturating_add(1);
        match term {
            Term::Not(_) => shape.clauses.swap(0, 1),
            Term::Lam(..) => {
                shape.lambda = true;
                shape.clauses = [1; 2];
                shape.iff_depth = 0;
            }
            Term::Forall(ty, _) | Term::Exists(ty, _) => {
                shape.quantified = true;
                shape.non_set_quantifier |= *ty != CoreType::Set;
            }
            _ => unreachable!(),
        }
        shape
    }

    fn binary<G>(term: &Term<G>, a: Self, b: Self) -> Self {
        let [an, ap] = a.clauses.map(usize::from);
        let [bn, bp] = b.clauses.map(usize::from);
        let mut iff_depth = a.iff_depth.max(b.iff_depth);
        let clauses = match term {
            Term::And(..) => [an * bn, ap + bp],
            Term::Or(..) => [an + bn, ap * bp],
            Term::Imp(..) => [ap + bn, an * bp],
            Term::Eq(CoreType::Prop, ..) => {
                iff_depth = iff_depth.saturating_add(1);
                [ap * bp + an * bn, an * bp + ap * bn]
            }
            _ => {
                iff_depth = 0;
                [1; 2]
            }
        };
        Self {
            clauses: clauses.map(|n| n.min(MAX_CLAUSES_PER_FORMULA + 1) as u8),
            quantified: a.quantified || b.quantified,
            non_set_quantifier: a.non_set_quantifier || b.non_set_quantifier,
            lambda: a.lambda || b.lambda,
            iff_depth,
            size: a.size.saturating_add(b.size).saturating_add(1),
        }
    }
}

pub(super) struct Analysis<G>(HashMap<*const Term<G>, Shape>);

impl<G> Analysis<G> {
    pub(super) fn new() -> Self {
        Self(HashMap::new())
    }

    pub(super) fn get(&self, node: &Term<G>) -> Shape {
        self.0[&ptr::from_ref(node)]
    }

    pub(super) fn inspect(&mut self, root: &Term<G>, work: &mut Work<'_>) -> Option<Shape> {
        self.0.clear();
        // Each node is billed exactly once, before descending into its children.
        let mut stack = vec![(root, false)];
        while let Some((node, returning)) = stack.pop() {
            let key = ptr::from_ref(node);
            if !returning {
                if self.0.contains_key(&key) {
                    continue;
                }
                work.charge(1)?;
            }
            let shape = match node {
                Term::Not(a) | Term::Lam(_, a) | Term::Forall(_, a) | Term::Exists(_, a) => {
                    if !returning {
                        stack.push((node, true));
                        stack.push((a, false));
                        continue;
                    }
                    Shape::unary(node, self.get(a))
                }
                Term::App(a, b)
                | Term::Eq(_, a, b)
                | Term::Imp(a, b)
                | Term::And(a, b)
                | Term::Or(a, b) => {
                    if !returning {
                        stack.push((node, true));
                        stack.push((b, false));
                        stack.push((a, false));
                        continue;
                    }
                    Shape::binary(node, self.get(a), self.get(b))
                }
                _ => Shape::ATOM,
            };
            self.0.insert(key, shape);
        }
        Some(self.get(root))
    }
}
