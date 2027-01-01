//! Bounded lexicographic path ordering for terms and predicate applications.
//!
//! The recursive calls compare subterms in the same direction. The two roots
//! and their argument slices stay borrowed for one comparison. All children
//! are real terms, so each side has at most one virtual root.

mod memo;
#[cfg(test)]
mod tests;

use super::{collect_vars_small_set, FoTerm, SmallVars, SymId, SymPrecedence, TermCmp};
use memo::Memo;
use std::cmp::Ordering;

const STEP_LIMIT: usize = 2_048;
const INLINE_PAIRS: usize = 64;

#[derive(Clone, Copy)]
pub(super) enum Node<'a> {
    Term(&'a FoTerm),
    Predicate(SymId, &'a [FoTerm]),
}

impl<'a> Node<'a> {
    fn application(self) -> Option<(SymId, &'a [FoTerm])> {
        match self {
            Self::Term(FoTerm::Var(_)) => None,
            Self::Term(FoTerm::App(head, args)) => Some((*head, args)),
            Self::Predicate(head, args) => Some((head, args)),
        }
    }

    fn same(self, other: Self) -> bool {
        match (self, other) {
            (Self::Term(l), Self::Term(r)) => l == r,
            _ => self.application() == other.application(),
        }
    }

    fn variables(self) -> SmallVars {
        let mut vars = SmallVars::new();
        match self {
            Self::Term(term) => collect_vars_small_set(term, &mut vars),
            Self::Predicate(_, args) => {
                for arg in args {
                    collect_vars_small_set(arg, &mut vars);
                }
            }
        }
        vars
    }

    /// A predicate contributes a single fixed root per side. A real term
    /// always has a non-null address. Keys never outlive the comparison.
    fn identity(self) -> *const FoTerm {
        match self {
            Self::Term(term) => std::ptr::from_ref(term),
            Self::Predicate(..) => std::ptr::null(),
        }
    }

    /// Only an established strict ordering permits discarding a literal.
    pub(super) fn dominates(self, other: Self, prec: &SymPrecedence) -> bool {
        !self.same(other)
            && other.variables().is_subset_of(&self.variables())
            && compare_direction(self, other, prec) == Some(true)
    }
}

pub(super) fn compare(s: &FoTerm, t: &FoTerm, prec: &SymPrecedence) -> TermCmp {
    if s == t {
        return TermCmp::Equal;
    }
    let (s, t) = (Node::Term(s), Node::Term(t));
    let (sv, tv) = (s.variables(), t.variables());
    let mut exhausted = false;
    if tv.is_subset_of(&sv) {
        match compare_direction(s, t, prec) {
            Some(true) => return TermCmp::Greater,
            Some(false) => {}
            None => exhausted = true,
        }
    }
    if sv.is_subset_of(&tv) {
        match compare_direction(t, s, prec) {
            Some(true) => return TermCmp::Less,
            Some(false) => {}
            None => exhausted = true,
        }
    }
    if exhausted {
        TermCmp::BudgetExhausted
    } else {
        TermCmp::Incomparable
    }
}

fn compare_direction(left: Node<'_>, right: Node<'_>, prec: &SymPrecedence) -> Option<bool> {
    Comparison::<INLINE_PAIRS>::new(prec, STEP_LIMIT).greater(left, right)
}

struct Comparison<'a, const N: usize> {
    prec: &'a SymPrecedence,
    remaining: usize,
    memo: Memo<N>,
}

impl<'a, const N: usize> Comparison<'a, N> {
    fn new(prec: &'a SymPrecedence, remaining: usize) -> Self {
        Self {
            prec,
            remaining,
            memo: Memo::new(),
        }
    }

    /// Charge each recursive visit, including hits. Propagate exhaustion
    /// independently of a completed negative comparison. At most STEP_LIMIT
    /// distinct pairs can be completed and stored in any direction.
    fn greater(&mut self, left: Node<'_>, right: Node<'_>) -> Option<bool> {
        self.remaining = self.remaining.checked_sub(1)?;
        let key = (left.identity(), right.identity());
        if let Some(known) = self.memo.get(key) {
            return Some(known);
        }
        let result = self.compute(left, right)?;
        self.memo.insert(key, result);
        Some(result)
    }

    fn compute(&mut self, left: Node<'_>, right: Node<'_>) -> Option<bool> {
        let Some((f, lhs)) = left.application() else {
            return Some(false);
        };
        if let Node::Term(FoTerm::Var(v)) = right {
            return Some(lhs.iter().any(|arg| arg.contains_var(*v)));
        }
        let (g, rhs) = right.application()?;
        for term in lhs {
            let child = Node::Term(term);
            if child.same(right) || self.greater(child, right)? {
                return Some(true);
            }
        }
        let tail = match self.prec.rank(f).cmp(&self.prec.rank(g)) {
            Ordering::Less => return Some(false),
            Ordering::Greater => rhs,
            Ordering::Equal => {
                let Some(i) = lhs.iter().zip(rhs).position(|(a, b)| a != b) else {
                    return Some(false);
                };
                if !self.greater(Node::Term(&lhs[i]), Node::Term(&rhs[i]))? {
                    return Some(false);
                }
                &rhs[i + 1..]
            }
        };
        for term in tail {
            if !self.greater(left, Node::Term(term))? {
                return Some(false);
            }
        }
        Some(true)
    }
}
