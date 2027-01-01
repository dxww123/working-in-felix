//! Follow the unique path between connected concrete terms. A congruence
//! edge refers only to child equalities established before that merge.
//! Justified merges form a forest, so later merges cannot change those paths.
use super::super::{
    calculus::StepOrigin,
    term::FoSubst,
    unify::{match_borrowed, BorrowedSubst},
};
use super::{
    unit, Attempt, ClauseArena, ClauseId, FoAtom, FoLit, FoTerm, Graph, Id, Meter, Miss,
    RawInputClause, Reason, MAX_PATH, MAX_SIZE,
};
use std::collections::HashMap;

impl Graph {
    fn chain(&self, start: Id, end: Id, meter: &mut Meter<'_>) -> Attempt<Vec<(Id, Id, Reason)>> {
        if start == end {
            return Ok(Vec::new());
        }
        let mut parent = HashMap::new();
        let mut pending = vec![start];
        while let Some(id) = pending.pop() {
            meter.visit(1)?;
            for &(next, reason) in &self.edges[id] {
                meter.visit(1)?;
                if next == start || parent.contains_key(&next) {
                    continue;
                }
                parent.insert(next, (id, reason));
                if next == end {
                    let mut trail = vec![];
                    let mut node = next;
                    while node != start {
                        let (src, why) = parent[&node];
                        trail.push((src, node, why));
                        node = src;
                    }
                    trail.reverse();
                    return Ok(trail);
                }
                pending.push(next);
            }
        }
        Err(Miss::Unsupported)
    }

    fn explain(
        &self,
        from: Id,
        to: Id,
        path: &mut Vec<usize>,
        steps: &mut Vec<Rewrite>,
        meter: &mut Meter<'_>,
    ) -> Attempt<()> {
        if from == to {
            return Ok(());
        }
        if path.len() >= MAX_PATH {
            return Err(Miss::Capacity);
        }
        for (a, b, reason) in self.chain(from, to, meter)? {
            match reason {
                Reason::Equation(slot, forward) => {
                    if steps.len() >= MAX_PATH {
                        return Err(Miss::Capacity);
                    }
                    meter.visit(path.len())?;
                    steps.push(Rewrite {
                        from: a,
                        to: b,
                        path: path.clone(),
                        slot,
                        forward,
                    });
                }
                Reason::Congruence => {
                    let left = &self.nodes[a];
                    let right = &self.nodes[b];
                    if left.0 != right.0 || left.1.len() != right.1.len() {
                        return Err(Miss::Unsupported);
                    }
                    for (i, (&x, &y)) in left.1.iter().zip(&right.1).enumerate() {
                        path.push(i);
                        self.explain(x, y, path, steps, meter)?;
                        path.pop();
                    }
                }
            }
        }
        Ok(())
    }
}

struct Rewrite {
    from: Id,
    to: Id,
    path: Vec<usize>,
    slot: usize,
    forward: bool,
}

impl Graph {
    pub(super) fn proof(
        &self,
        inputs: &[RawInputClause],
        goal: usize,
        l: Id,
        r: Id,
        meter: &mut Meter<'_>,
    ) -> Attempt<(ClauseArena, ClauseId)> {
        let mut steps = Vec::new();
        self.explain(l, r, &mut vec![], &mut steps, meter)?;
        let mut arena = ClauseArena::new();
        let mut ids = HashMap::new();
        let mut input = |i: usize, arena: &mut ClauseArena| {
            *ids.entry(i).or_insert_with(|| {
                arena.alloc(
                    inputs[i].lits.clone(),
                    StepOrigin::Input(inputs[i].meta.clone()),
                    0,
                    0,
                )
            })
        };
        let mut target = input(goal, &mut arena);
        meter.visit(self.sizes[l] + self.sizes[r])?;
        let mut left = self.term(l);
        let right = self.term(r);
        for step in steps {
            meter.emit()?;
            meter.visit(
                self.sizes[step.from] + self.sizes[step.to] + left.weight() + right.weight(),
            )?;
            let from = self.term(step.from);
            let to = self.term(step.to);
            let (true, x, y) = unit(&inputs[step.slot]).ok_or(Miss::Unsupported)? else {
                return Err(Miss::Unsupported);
            };
            let (a, b) = if step.forward { (x, y) } else { (y, x) };
            // In reverse, erasing rules need the destination too to bind
            // the variables no longer present on the matched side.
            let mut subst = BorrowedSubst::new();
            if !match_borrowed(a, &from, &[], &mut subst)
                || !match_borrowed(b, &to, &[], &mut subst)
            {
                return Err(Miss::Unsupported);
            }
            let mut current = &left;
            for &idx in &step.path {
                let FoTerm::App(_, args) = current else {
                    return Err(Miss::Unsupported);
                };
                current = args.get(idx).ok_or(Miss::Unsupported)?;
            }
            if current != &from {
                return Err(Miss::Unsupported);
            }
            left = left.replace_at(&step.path, &to).ok_or(Miss::Unsupported)?;
            if left.weight() > 2 * MAX_SIZE {
                return Err(Miss::Capacity);
            }
            let atom = FoAtom::Eq(left.clone(), right.clone());
            let eq_c = input(step.slot, &mut arena);
            target = arena.alloc(
                vec![FoLit {
                    positive: false,
                    atom,
                }],
                StepOrigin::Demodulation {
                    eq_c,
                    lhs_to_rhs: step.forward,
                    target_c: target,
                    target_lit: 0,
                    arg_index: 0,
                    path: step.path,
                    matcher: subst.to_owned_subst(),
                },
                0,
                0,
            );
        }
        if left != right {
            return Err(Miss::Unsupported);
        }
        meter.emit()?;
        let empty = arena.alloc(
            vec![],
            StepOrigin::EqualityResolution {
                parent: target,
                lit: 0,
                mgu: FoSubst::new(),
            },
            0,
            0,
        );
        Ok((arena, empty))
    }
}
