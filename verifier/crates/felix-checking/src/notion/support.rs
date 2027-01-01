//! Finite support for notion witnesses and undetermined rule parameters.
//! Values are candidates, never proofs. A selected assignment still has to
//! discharge the original, unsplit premises and replay the complete rule.

use std::collections::{BTreeSet, HashSet};

use felix_core::{CanonicalTerm, CoreIntrinsicTag, CoreType};
use felix_kernel::ProofContext;

use crate::identity::GlobalId;

use super::evaluation::SearchBudget;
use super::formula_index::{collect_outer_binder_slots, is_goal_positive, substitute_slots};
use super::rule::CompiledRuleData;

type Term = CanonicalTerm<GlobalId>;

/// Enumerate complete set operands in a formula. Under quantifiers a closed
/// operand still belongs to the outer scope, but a local witness never does.
/// Only provider applications and pairs expose their individual arguments.
fn operands(formula: &Term, budget: &mut SearchBudget<'_>) -> Vec<Term> {
    let mut stack = vec![(formula, 0, false)];
    let mut visited = HashSet::new();
    let mut out = Vec::new();
    while let Some((term, depth, is_operand)) = stack.pop() {
        if !visited.insert((std::ptr::from_ref(term), depth, is_operand)) {
            continue;
        }
        if !budget.charge_inspection() {
            break;
        }
        if is_operand {
            if depth == 0 {
                out.push(term.clone());
            } else if let Some(independent) =
                crate::elaboration::unshift_canonical_dag(term, depth, 0, None)
            {
                out.push(independent);
            }
        }
        match term {
            Term::App(_, _) => {
                let (head, args) = term.application_spine();
                if !is_operand
                    || matches!(
                        head,
                        Term::Global(_) | Term::Intrinsic(CoreIntrinsicTag::OrderedPair)
                    )
                {
                    stack.extend(args.into_iter().rev().map(|arg| (arg, depth, true)));
                }
            }
            Term::Eq(CoreType::Set, l, r) => {
                stack.push((r, depth, true));
                stack.push((l, depth, true));
            }
            Term::And(l, r) | Term::Or(l, r) | Term::Imp(l, r) | Term::Eq(CoreType::Prop, l, r) => {
                stack.push((r, depth, false));
                stack.push((l, depth, false));
            }
            Term::Not(p) => stack.push((p, depth, false)),
            Term::Exists(_, b) | Term::Forall(_, b) => stack.push((b, depth + 1, false)),
            _ => {}
        }
    }
    out
}

/// Deterministic mixed-radix counter, independent of the size of its product.
/// Template expansion and parameter discovery both consume the query budget.
fn assignments(
    mut row: Vec<Term>,
    slots: &[usize],
    values: &[Term],
    budget: &mut SearchBudget<'_>,
    mut visit: impl FnMut(&[Term]) -> bool,
) {
    if !slots.is_empty() && values.is_empty() {
        return;
    }
    let mut digits = vec![0; slots.len()];
    while budget.charge_inspection() {
        for (&slot, &i) in slots.iter().zip(&digits) {
            row[slot] = values[i].clone();
        }
        if !visit(&row) {
            return;
        }
        let Some(i) = digits.iter().rposition(|d| *d + 1 < values.len()) else {
            return;
        };
        digits[i] += 1;
        digits[i + 1..].fill(0);
    }
}

#[derive(Default)]
pub(super) struct ScopeSupport {
    pub(super) values: Vec<Term>,
    seen: HashSet<Term>,
}

impl ScopeSupport {
    /// Freeze the input domain before any backward rule instantiation.
    /// Derived facts and generated templates cannot feed a second layer.
    pub(super) fn new(
        ctx: &ProofContext<GlobalId>,
        goal: &Term,
        budget: &mut SearchBudget<'_>,
    ) -> Self {
        let mut support = Self::default();
        for (i, ty) in ctx.types().iter().enumerate() {
            if *ty == CoreType::Set {
                support.insert(Term::Bound(i));
            }
        }
        for formula in std::iter::once(goal).chain(ctx.hypotheses().iter().map(|h| h.term())) {
            for t in operands(formula, budget) {
                if !support.seen.contains(&t) && is_set(ctx, &t) {
                    support.insert(t);
                }
            }
        }
        support
    }

    fn insert(&mut self, value: Term) {
        if self.seen.insert(value.clone()) {
            self.values.push(value);
        }
    }

    /// Atomic premises bind through indexed fact rows. Only whole positive
    /// premises (or a vacuous binder) justify opening the finite domain.
    /// Otherwise an unrelated R(x,y) -> P(x) would demand every R(x, _)
    /// before the next indexed classification for P(x) gets a chance.
    pub(super) fn can_complete(rule: &CompiledRuleData, row: &[Option<Term>]) -> bool {
        row.iter().enumerate().all(|(slot, value)| {
            value.is_some()
                || (rule.binder_types[slot] == CoreType::Set
                    && (!rule.premise_slots.contains(&slot)
                        || rule.premise_leaves.iter().any(|leaf| {
                            leaf.head.is_none()
                                && leaf.free_slots.contains(&slot)
                                && is_goal_positive(&leaf.formula)
                        })))
        })
    }

    /// Direct joins with exact facts are preferred. A positive compound
    /// premise can also be established by introduction (e.g. one disjunct);
    /// in that case no matching whole fact need have been supplied at all.
    pub(super) fn complete(
        &self,
        ctx: &ProofContext<GlobalId>,
        rule: &CompiledRuleData,
        initial: &[Option<Term>],
        out: &mut Vec<Vec<Term>>,
        cap: usize,
        budget: &mut SearchBudget<'_>,
    ) {
        if out.len() >= cap {
            return;
        }
        let missing: Vec<_> = initial
            .iter()
            .enumerate()
            .filter_map(|(i, t)| t.is_none().then_some(i))
            .collect();
        // An unused slot is irrelevant to substitution, but forall elimination
        // still requires a real value. Never manufacture a default witness.
        let row: Vec<_> = initial
            .iter()
            .enumerate()
            .map(|(i, t)| t.clone().unwrap_or(Term::Bound(initial.len() - 1 - i)))
            .collect();
        let mut domain = Self::default();
        // Prefer fully specified operands such as the pair in X = (A,A)
        // where A was assigned by the conclusion. Free slots in the other
        // templates range over the original inputs only.
        let mut templates = Vec::new();
        for premise in &rule.raw_premises {
            for term in operands(premise, budget) {
                if matches!(term, Term::Bound(_)) {
                    continue;
                }
                let mut slots = BTreeSet::new();
                collect_outer_binder_slots(&term, initial.len(), &mut slots);
                if slots
                    .iter()
                    .any(|&i| initial[i].as_ref().is_some_and(|t| !self.seen.contains(t)))
                {
                    continue;
                }
                let free: Vec<_> = slots
                    .into_iter()
                    .filter(|&i| initial[i].is_none())
                    .collect();
                if free.is_empty() {
                    let value = substitute_slots(&term, &row);
                    if is_set(ctx, &value) {
                        domain.insert(value);
                    }
                } else {
                    templates.push((term, free));
                }
            }
        }
        for value in &self.values {
            if domain.values.len() >= cap {
                break;
            }
            domain.insert(value.clone());
        }
        for (term, free) in templates {
            if domain.values.len() >= cap {
                break;
            }
            assignments(row.clone(), &free, &self.values, budget, |subst| {
                let value = substitute_slots(&term, subst);
                if is_set(ctx, &value) {
                    domain.insert(value);
                }
                domain.values.len() < cap
            });
        }
        assignments(row, &missing, &domain.values, budget, |subst| {
            if !out.iter().any(|existing| existing == subst) {
                out.push(subst.to_vec());
            }
            out.len() < cap
        });
    }
}

fn is_set(ctx: &ProofContext<GlobalId>, t: &Term) -> bool {
    ctx.scoped_term(t)
        .is_ok_and(|s| *s.core_type() == CoreType::Set)
}
