//! Supplemental typing rules for implicit obligations. A classification
//! can be relevant through a domain in a guard even when the operation in
//! its conclusion is absent from the goal. Index these edges at registration.
use super::*;

#[derive(Clone, Debug, Default)]
pub(in crate::declaration) struct TypingIndex {
    by_carrier: BTreeMap<GlobalId, Vec<(Role, usize)>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Role {
    Elimination,
    Introduction,
}

impl TypingIndex {
    pub(in crate::declaration) fn add(&mut self, index: usize, term: &Term) {
        if let Some((role, carrier)) = typing_edge(term) {
            self.by_carrier
                .entry(carrier)
                .or_default()
                .push((role, index));
        }
    }
}

impl ModuleDriver {
    pub(super) fn implicit_typing_rules(
        &self,
        active: &BTreeSet<GlobalId>,
    ) -> Vec<(&String, &Fact)> {
        let mut candidates = Vec::new();
        for id in active {
            let Some(bucket) = self.typing_index.by_carrier.get(id) else {
                continue;
            };
            for &(role, index) in bucket {
                let (owner, marker, _, _, fact) = &self.classifications[index];
                // The index only suggests candidates. Require a visible published
                // fact with the same statement, even after merging module seeds.
                if self.is_module_visible(*owner) && self.facts.get(marker) == Some(fact) {
                    candidates.push((
                        (role, self.search_order.owner(*owner), index),
                        (marker, fact),
                    ));
                }
            }
        }
        candidates.sort_unstable_by_key(|(key, _)| *key);
        candidates.into_iter().map(|(_, fact)| fact).collect()
    }
}

// Use binder levels so rearranging declarations or interleaving a guard
// with a quantifier cannot change which input a guard constrains.
fn level(term: &Term, depth: usize) -> Option<usize> {
    let Term::Bound(index) = term else {
        return None;
    };
    depth.checked_sub(*index)?.checked_sub(1)
}

#[derive(Clone, Copy)]
enum Domain {
    Parameter(usize),
    Family(GlobalId, usize, usize),
}

fn domain(term: &Term, depth: usize) -> Option<Domain> {
    if let Some(parameter) = level(term, depth) {
        return Some(Domain::Parameter(parameter));
    }
    let (Term::Global(family), source, target) = binary(term)? else {
        return None;
    };
    Some(Domain::Family(
        *family,
        level(source, depth)?,
        level(target, depth)?,
    ))
}

/// Match a binary operation with two independently guarded operands.
/// All guards stay in the submitted rule. This determines relevance only.
fn typing_edge(mut term: &Term) -> Option<(Role, GlobalId)> {
    let mut depth = 0;
    let mut inputs = [None; 4];
    loop {
        match term {
            Term::Forall(CoreType::Set, body) if depth < inputs.len() => {
                depth += 1;
                term = body;
            }
            Term::Imp(guard, rest) => {
                let mut record = |atom| {
                    let (value, carrier) = member_parts(atom)?;
                    let input = &mut inputs[level(value, depth)?];
                    if input.is_some() {
                        return None;
                    }
                    *input = Some(domain(carrier, depth)?);
                    Some(())
                };
                if let Term::And(left, right) = guard.as_ref() {
                    record(left)?;
                    record(right)?;
                } else {
                    record(guard)?;
                }
                term = rest;
            }
            _ => break,
        }
    }
    let (value, carrier) = member_parts(term)?;
    let (op, first, second) = binary(value)?;
    let first = level(first, depth)?;
    let second = level(second, depth)?;
    let (role, key, a, b) = match (op, inputs[first]?, inputs[second]?, domain(carrier, depth)?) {
        // A family in an input guard relates the argument's domain to the result.
        (
            Term::Global(_),
            Domain::Family(family, a, b),
            Domain::Parameter(x),
            Domain::Parameter(y),
        ) if (a, b) == (x, y) => (Role::Elimination, family, a, b),
        // Both components must be guarded by the corresponding factor.
        (
            Term::Intrinsic(CoreIntrinsicTag::OrderedPair),
            Domain::Parameter(x),
            Domain::Parameter(y),
            Domain::Family(family, a, b),
        ) if (a, b) == (x, y) => (Role::Introduction, family, a, b),
        _ => return None,
    };
    let mut variables = [first, second, a, b];
    variables.sort_unstable();
    (variables == [0, 1, 2, 3] && inputs[a].is_none() && inputs[b].is_none()).then_some((role, key))
}
