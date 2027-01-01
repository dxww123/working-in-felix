//! Short links between a goal and the local facts that mention its arguments.
//! All matches here are search hints. The full first-order or higher-order
//! proof still has to be built from the selected assumptions and premises.
use super::*;

pub(super) struct Slice {
    pub indices: Vec<usize>,
    pub primitive: bool,
    pub cap: usize,
}

fn binary<G>(t: &Term<G>, tag: Tag) -> Option<(&Term<G>, &Term<G>)> {
    let App(f, b) = t else {
        return None;
    };
    let App(h, a) = f.as_ref() else {
        return None;
    };
    matches!(h.as_ref(),Intrinsic(op) if *op==tag).then_some((a, b))
}

fn alias<'a, G: Clone + Ord>(
    ctx: &'a ProofContext<G>,
    name: &Term<G>,
    limit: &mut BudgetTracker,
) -> Option<(usize, &'a Term<G>)> {
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if !limit.consume_work(1) {
            return None;
        }
        let Eq(_, lhs, rhs) = h.term() else {
            continue;
        };
        if lhs.as_ref() == name {
            return Some((i, rhs));
        }
    }
    None
}

/// Two named sets may differ only by one argument of the same constructor.
/// Retain a pointwise equation about the differing arguments under its guard.
fn pointwise<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    a: &Term<G>,
    b: &Term<G>,
    limit: &mut BudgetTracker,
) -> Option<Slice> {
    if !matches!((a, b), (Bound(_), Bound(_))) {
        return None;
    }
    let (i, x) = alias(ctx, a, limit)?;
    let (j, y) = alias(ctx, b, limit)?;
    let (f, left) = x.application_spine();
    let (g, right) = y.application_spine();
    if f != g || left.len() != right.len() {
        return None;
    }
    let mut differences = left.into_iter().zip(right).filter(|(x, y)| x != y);
    let (u, v) = differences.next()?;
    if differences.next().is_some() {
        return None;
    }
    let u = felix_core::shift_canonical(1, 0, u);
    let v = felix_core::shift_canonical(1, 0, v);
    for (k, h) in ctx.hypotheses().iter().enumerate() {
        if !limit.consume_work(1) {
            return None;
        }
        let Forall(Set, body) = h.term() else {
            continue;
        };
        let Imp(_, eq) = body.as_ref() else {
            continue;
        };
        let Eq(Set, l, r) = eq.as_ref() else {
            continue;
        };
        let (head, ls) = l.application_spine();
        let (other, rs) = r.application_spine();
        if head == other
            && ((ls.contains(&&u) && rs.contains(&&v)) || (ls.contains(&&v) && rs.contains(&&u)))
        {
            let mut indices = vec![i, j, k];
            indices.sort_unstable();
            return Some(Slice {
                indices,
                primitive: false,
                cap: 32768,
            });
        }
    }
    None
}

/// A constructed object can inherit its type from a value inside the
/// defining expression. Select the value only when its type also occurs in
/// the requested type. Nested applications are traversed without recursion.
fn input_type<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    item: &Term<G>,
    ty: &Term<G>,
    limit: &mut BudgetTracker,
) -> Option<Slice> {
    if !matches!(item, Bound(_)) || !matches!(ty, App(..)) {
        return None;
    }
    let (index, value) = alias(ctx, item, limit)?;
    let (_, types) = ty.application_spine();
    let mut nested = BTreeSet::new();
    let mut pending = vec![value];
    while let Some(t) = pending.pop() {
        if !limit.consume_work(1) {
            return None;
        }
        if let App(f, x) = t {
            if nested.insert(t) {
                pending.push(x);
                pending.push(f);
            }
        }
    }
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        if !limit.consume_work(1) {
            return None;
        }
        let Some((v, t)) = binary(h.term(), Tag::Member) else {
            continue;
        };
        if types.contains(&t) && nested.contains(v) {
            return Some(Slice {
                indices: vec![index, i],
                primitive: false,
                cap: 8192,
            });
        }
    }
    None
}

pub(super) fn direct<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    limit: &mut BudgetTracker,
) -> Option<Slice> {
    if let Eq(Set, a, b) = goal {
        return pointwise(ctx, a, b, limit);
    }
    if let Some((x, ty)) = binary(goal, Tag::Member) {
        return input_type(ctx, x, ty, limit);
    }
    if !matches!(goal, App(..)) {
        return None;
    }
    let (_, args) = goal.application_spine();
    if args.len() != 2 {
        return None;
    }
    for (i, h) in ctx.hypotheses().iter().enumerate() {
        let mut parts = vec![h.term()];
        while let Some(part) = parts.pop() {
            if !limit.consume_work(1) {
                return None;
            }
            if let And(a, b) = part {
                parts.extend([a.as_ref(), b.as_ref()]);
                continue;
            }
            let Some((item, set)) = binary(part, Tag::Member) else {
                continue;
            };
            // The same arguments occur as the components of a relation pair.
            if binary(item, Tag::OrderedPair) == Some((args[0], args[1])) {
                return Some(Slice {
                    indices: vec![i],
                    primitive: true,
                    cap: 8192,
                });
            }
            // A local family of sets may encode the requested property
            // directly in its predicate, after specializing its parameters.
            let head = set.application_spine().0;
            if args.contains(&item) && matches!(head, Bound(_)) {
                if let Some((k, Lam(..))) = alias(ctx, head, limit) {
                    return Some(Slice {
                        indices: vec![i, k],
                        primitive: true,
                        cap: 8192,
                    });
                }
            }
        }
    }
    None
}
