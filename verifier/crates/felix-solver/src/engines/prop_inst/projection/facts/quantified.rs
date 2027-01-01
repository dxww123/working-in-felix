//! Transport an existing quantified hypothesis through already established
//! equalities. A subterm that mentions a variable bound inside the guard
//! cannot be replaced by a term from the ambient proof context.
use super::*;
use crate::engines::patterns::substitution::{build_leibniz_pred, replace_subterm};

impl<G: Clone + Ord> Local<'_, G> {
    pub(in super::super) fn quantified(
        &mut self,
        goal: &Term<G>,
        rec: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        for (id, f) in self.pool.facts.iter().enumerate() {
            if std::mem::discriminant(&f.term) != std::mem::discriminant(goal) {
                continue;
            }
            let mut pairs = Vec::new();
            let mut fuel = MAX_DEPTH * 2;
            if !self.differences(&f.term, goal, 0, MAX_DEPTH * 2, &mut pairs, &mut fuel) {
                continue;
            }
            let mut current = f.term.clone();
            let mut path = Vec::new();
            for (lhs, rhs) in pairs {
                let (next, changed) = replace_subterm(&current, &lhs, &rhs, 0);
                if changed {
                    let predicate = build_leibniz_pred(&current, &lhs)?;
                    path.push((lhs, rhs, predicate, next.clone()));
                    current = next;
                }
            }
            if &current != goal {
                continue;
            }
            let mut proof = self.pool.materialize(id, self.ctx, rec).ok()?;
            for (a, b, predicate, target) in path {
                let equality = self.congruence(&a, &b, rec)?;
                proof = rec
                    .prove_subst_eq_in(self.ctx, proof, equality, &predicate, &target)
                    .ok()?;
            }
            return Some(proof);
        }
        None
    }

    fn differences(
        &self,
        a: &Term<G>,
        b: &Term<G>,
        binders: usize,
        depth: usize,
        out: &mut Vec<(Term<G>, Term<G>)>,
        fuel: &mut usize,
    ) -> bool {
        use Term::*;
        if a == b {
            return true;
        }
        if depth == 0 || out.len() >= MAX_DEPTH {
            return false;
        }
        if matches!(
            (a, b),
            (
                App(..) | Bound(_) | Global(_) | Lam(..),
                App(..) | Bound(_) | Global(_) | Lam(..)
            )
        ) && !contains_bound_below(a, binders)
            && !contains_bound_below(b, binders)
        {
            let from = unshift_canonical(binders, 0, a);
            let to = unshift_canonical(binders, 0, b);
            if self
                .equations
                .get(&from)
                .is_some_and(|aliases| aliases.iter().any(|(target, _, _)| *target == to))
            {
                out.push((from, to));
                return true;
            }
            // Expand only a rigid name that must expose a constructor.
            // A nested alias can then be replaced in the next passage.
            if matches!((&from, &to), (Bound(_), App(..))) {
                // A local name can have multiple defining equalities.
                // A disagreement beneath a binder invalidates only that
                // candidate. Do not keep its abandoned substitution trail.
                if let Some(defs) = self.equations.get(&from) {
                    let checkpoint = out.len();
                    for (value, _, _) in defs
                        .iter()
                        .filter(|(x, _, flip)| !*flip && matches!(x, App(..)))
                    {
                        *fuel = fuel.saturating_sub(1);
                        if *fuel == 0 {
                            return false;
                        }
                        out.push((from.clone(), value.clone()));
                        if self.differences(value, &to, 0, depth - 1, out, fuel) {
                            return true;
                        }
                        out.truncate(checkpoint);
                    }
                }
            }
        }
        match (a, b) {
            (Forall(ta, x), Forall(tb, y))
            | (Exists(ta, x), Exists(tb, y))
            | (Lam(ta, x), Lam(tb, y))
                if ta == tb =>
            {
                self.differences(x, y, binders + 1, depth - 1, out, fuel)
            }
            (Eq(ta, x, y), Eq(tb, u, v)) if ta == tb => {
                self.differences(x, u, binders, depth - 1, out, fuel)
                    && self.differences(y, v, binders, depth - 1, out, fuel)
            }
            (App(x, y), App(u, v)) | (Imp(x, y), Imp(u, v)) | (And(x, y), And(u, v)) => {
                self.differences(x, u, binders, depth - 1, out, fuel)
                    && self.differences(y, v, binders, depth - 1, out, fuel)
            }
            _ => false,
        }
    }
}
