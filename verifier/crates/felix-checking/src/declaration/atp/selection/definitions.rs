//! Small, unguarded definitions over the intrinsic set operations.
//! Use the published equation for the referenced symbol. A similarly
//! named theorem or a definition with another dependency does not qualify.
use super::*;
use CoreIntrinsicTag::{Empty, FamilyUnion, PairSet};
use TermPattern::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum TermPattern {
    Inclusion,
    Insertion,
    Singleton,
    BinaryUnion,
    Intersection,
    Difference,
}

impl ModuleDriver {
    pub(super) fn primitive_set_definitions(&self, seeds: &[GlobalId]) -> Vec<&(String, Fact)> {
        let mut candidates = Vec::new();
        for id in seeds.iter().copied().collect::<BTreeSet<_>>() {
            let Some(entry @ (name, fact)) = self.visible_definition_fact(id) else {
                continue;
            };
            if let Some(kind) = definition_kind(id, fact.term()) {
                if self.facts.get(name) == Some(fact) {
                    candidates.push(((kind, self.search_order.global(id)), entry));
                }
            }
        }
        candidates.sort_unstable_by_key(|(key, _)| *key);
        candidates.into_iter().map(|(_, entry)| entry).collect()
    }
}

fn union_operands(term: &Term) -> Option<(&Term, &Term)> {
    let Term::App(op, parts) = term else {
        return None;
    };
    if !matches!(op.as_ref(), Term::Intrinsic(FamilyUnion)) {
        return None;
    }
    let (Term::Intrinsic(PairSet), a, b) = binary(parts)? else {
        return None;
    };
    Some((a, b))
}

fn repeated_element(term: &Term) -> Option<&Term> {
    let (Term::Intrinsic(PairSet), a, b) = binary(term)? else {
        return None;
    };
    (a == b).then_some(a)
}

pub(in crate::declaration::atp) fn singleton_element(term: &Term) -> Option<&Term> {
    if let Some((pair, Term::Intrinsic(Empty))) = union_operands(term) {
        repeated_element(pair)
    } else {
        repeated_element(term)
    }
}

fn element_condition(term: &Term) -> Option<TermPattern> {
    let (first, second, kind) = match term {
        Term::Imp(a, b) => (a.as_ref(), b.as_ref(), Inclusion),
        Term::And(a, b) => match b.as_ref() {
            Term::Not(inner) => (a.as_ref(), inner.as_ref(), Difference),
            b => (a.as_ref(), b, Intersection),
        },
        _ => return None,
    };
    let (Term::Bound(0), Term::Bound(x)) = member_parts(first)? else {
        return None;
    };
    let (Term::Bound(0), Term::Bound(y)) = member_parts(second)? else {
        return None;
    };
    matches!((*x, *y), (1, 2) | (2, 1)).then_some(kind)
}

fn definition_kind(id: GlobalId, mut equation: &Term) -> Option<TermPattern> {
    let mut depth = 0;
    while let Term::Forall(CoreType::Set, body) = equation {
        depth += 1;
        if depth > 3 {
            return None;
        }
        equation = body;
    }
    let Term::Eq(ty, lhs, rhs) = equation else {
        return None;
    };
    let head = match (depth, ty) {
        (3, CoreType::Prop) => {
            let (Term::Bound(0), set) = member_parts(lhs)? else {
                return None;
            };
            set
        }
        (1, CoreType::Set) if singleton_element(rhs) == Some(&Term::Bound(0)) => {
            let Term::App(op, x) = lhs.as_ref() else {
                return None;
            };
            return (**op == Term::Global(id) && **x == Term::Bound(0)).then_some(Singleton);
        }
        (2, CoreType::Set | CoreType::Prop) => lhs.as_ref(),
        _ => return None,
    };
    let (Term::Global(gid), Term::Bound(x), Term::Bound(y)) = binary(head)? else {
        return None;
    };
    if *gid != id || (*x, *y) != (depth - 1, depth - 2) {
        return None;
    }
    match (ty, rhs.as_ref()) {
        (CoreType::Prop, Term::Forall(CoreType::Set, body)) if depth == 2 => {
            element_condition(body).filter(|kind| *kind == Inclusion)
        }
        (CoreType::Prop, body) if depth == 3 => {
            element_condition(body).filter(|kind| *kind != Inclusion)
        }
        (CoreType::Set, body) => {
            let (left, right) = union_operands(body)?;
            match (left, right) {
                (Term::Bound(1), Term::Bound(0)) => Some(BinaryUnion),
                (_, Term::Bound(0)) if repeated_element(left) == Some(&Term::Bound(1)) => {
                    Some(Insertion)
                }
                _ => None,
            }
        }
        _ => None,
    }
}
