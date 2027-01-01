//! Match a closed universal equation against both goal classes, including
//! local aliases for compound expressions. The search never merges a
//! conditional equality into the ground forest. Its guards and all changes
//! of representative must have individual proofs.

use super::super::facts::FactRecipe;
use super::*;
use CanonicalTerm as T;

const MAX_ARGS: usize = 8;
const MAX_GUARDS: usize = 8;
type Slots = [Option<usize>; MAX_ARGS];

// A bridge starts at an existing node and ends at the instantiated pattern.
// Applications introduced by substitution need not exist in the forest.
enum Bridge {
    Known(usize, usize),
    App(usize, usize, Box<(Bridge, Bridge)>),
}

impl Bridge {
    fn unchanged(&self) -> bool {
        matches!(self, Self::Known(a,b) if a == b)
    }

    fn prove<G: Clone + Ord>(
        &self,
        cc: &CcEngine<'_, G>,
        ev: &mut Evidence<'_, '_, G>,
        rec: &mut ProofReconstructor<'_, G>,
        work: &mut Work<'_>,
    ) -> Search<BuiltProof<G>> {
        match self {
            Self::Known(from, to) => cc.explain(*from, *to, ev, rec, work),
            Self::App(from, member, children) => {
                let f = children.0.prove(cc, ev, rec, work)?;
                let a = children.1.prove(cc, ev, rec, work)?;
                let pf = rec.prove_cong_app(f, a).map_err(|e| e.reason())?;
                if from == member {
                    return Ok(pf);
                }
                let first = cc.explain(*from, *member, ev, rec, work)?;
                rec.prove_trans_in(ev.ctx, first, pf)
                    .map_err(|e| e.reason())
            }
        }
    }
}

struct Matcher<'a, 'b, G> {
    cc: &'a CcEngine<'b, G>,
    remaining: usize,
}

impl<G: Clone + Ord> Matcher<'_, '_, G> {
    // A name may denote several compound expressions. Its first expansion
    // can bind variables in a way incompatible with the other side. Keep a bounded stack of alternative class members and
    // solve the two patterns together before constructing either proof.
    fn bindings<'t>(
        &mut self,
        left: (&'t T<G>, usize),
        right: (&'t T<G>, usize),
        work: &mut Work<'_>,
    ) -> Search<Option<Slots>> {
        let mut states = vec![(vec![right, left], [None; MAX_ARGS])];
        'state: while let Some((mut todo, mut slots)) = states.pop() {
            'pattern: while let Some((pat, id)) = todo.pop() {
                let mut member = id;
                let mut application = None;
                loop {
                    if self.remaining == 0 {
                        return Ok(None);
                    }
                    work.visit(1)?;
                    self.remaining -= 1;
                    let node = &self.cc.nodes[member];
                    match pat {
                        T::Bound(i) if *i < MAX_ARGS => {
                            if *slots[*i].get_or_insert(id) == member {
                                continue 'pattern;
                            }
                        }
                        T::Global(_) | T::Intrinsic(_) if pat == node.term => continue 'pattern,
                        T::App(p, q) => {
                            if let Some((f, a)) = node.app {
                                let parts = [(q.as_ref(), a), (p.as_ref(), f)];
                                if application.is_none() {
                                    application = Some(parts);
                                } else if states.len() < 8 && todo.len() < 32 {
                                    work.visit(todo.len() + 2)?;
                                    let mut next = todo.clone();
                                    next.extend(parts);
                                    states.push((next, slots));
                                }
                            }
                        }
                        _ => {}
                    }
                    member = self.cc.next_member[member];
                    if member == id {
                        break;
                    }
                }
                if let Some(parts) = application {
                    if todo.len() >= 32 {
                        continue 'state;
                    }
                    todo.extend(parts);
                } else {
                    continue 'state;
                }
            }
            return Ok(Some(slots));
        }
        Ok(None)
    }

    fn bridge(
        &mut self,
        pat: &T<G>,
        id: usize,
        slots: &Slots,
        depth: usize,
        work: &mut Work<'_>,
    ) -> Search<Option<Bridge>> {
        if depth == 0 || self.remaining == 0 {
            return Ok(None);
        }
        let mut member = id;
        loop {
            if self.remaining == 0 {
                return Ok(None);
            }
            self.remaining -= 1;
            work.visit(1)?;
            let node = &self.cc.nodes[member];
            match pat {
                T::Bound(i) if *i < MAX_ARGS => {
                    let Some(chosen) = slots[*i] else {
                        return Ok(None);
                    };
                    if member == chosen {
                        return Ok(Some(Bridge::Known(id, chosen)));
                    }
                }
                T::Global(_) | T::Intrinsic(_) if pat == node.term => {
                    return Ok(Some(Bridge::Known(id, member)));
                }
                T::App(p, q) => {
                    if let Some((f, a)) = node.app {
                        if let Some(left) = self.bridge(p, f, slots, depth - 1, work)? {
                            if let Some(right) = self.bridge(q, a, slots, depth - 1, work)? {
                                if left.unchanged() && right.unchanged() {
                                    return Ok(Some(Bridge::Known(id, member)));
                                }
                                return Ok(Some(Bridge::App(id, member, Box::new((left, right)))));
                            }
                        }
                    }
                }
                _ => {}
            }
            member = self.cc.next_member[member];
            if member == id {
                return Ok(None);
            }
        }
    }
}

impl<G: Clone + Ord> CcEngine<'_, G> {
    pub(in crate::engines::congruence) fn guarded_equation(
        &self,
        (lhs, rhs): (usize, usize),
        atoms: &[(usize, usize)],
        proof: &mut ProofGoal<'_, '_, G>,
        rec: &mut ProofReconstructor<'_, G>,
        work: &mut Work<'_>,
    ) -> Search<Option<BuiltProof<G>>> {
        let mut matcher = Matcher {
            cc: self,
            remaining: 3072,
        };
        for (index, fact) in proof.facts.iter().enumerate().rev() {
            match fact.recipe {
                FactRecipe::Premise(_) => {}
                FactRecipe::AndLeft(_) | FactRecipe::AndRight(_) => {
                    work.visit(1)?;
                    continue;
                }
                _ => break,
            }
            if matcher.remaining == 0 {
                break;
            }
            work.visit(1)?;
            let mut rest = fact.term;
            let mut n = 0;
            while let T::Forall(CoreType::Set, body) = rest {
                if n == MAX_ARGS {
                    break;
                }
                n += 1;
                rest = body;
            }
            if n == 0 {
                continue;
            }
            let mut guards = Vec::new();
            while let T::Imp(g, body) = rest {
                if guards.len() == MAX_GUARDS || !matches!(g.as_ref(), T::App(..) | T::Global(_)) {
                    break;
                }
                guards.push(g.as_ref());
                rest = body;
            }
            let T::Eq(CoreType::Set, l, r) = rest else {
                continue;
            };
            'direction: for (a, b, flip) in [(lhs, rhs, false), (rhs, lhs, true)] {
                let Some(slots) = matcher.bindings((l, a), (r, b), work)? else {
                    continue;
                };
                if slots[..n].iter().any(Option::is_none) {
                    continue;
                }
                let Some(left) = matcher.bridge(l, a, &slots, 32, work)? else {
                    continue;
                };
                let Some(right) = matcher.bridge(r, b, &slots, 32, work)? else {
                    continue;
                };
                let mut inputs = Vec::new();
                'guard: for g in &guards {
                    for &(node, source) in atoms {
                        if matcher.remaining == 0 {
                            return Ok(None);
                        }
                        if let Some(path) = matcher.bridge(g, node, &slots, 32, work)? {
                            inputs.push((source, path));
                            continue 'guard;
                        }
                    }
                    continue 'direction;
                }
                let result = work.attempt(proof.goal, rec, |work, rec| {
                    let mut ev = Evidence {
                        ctx: proof.ctx,
                        facts: proof.facts,
                        materialize: proof.materialize,
                        cache: HashMap::new(),
                    };
                    let mut theorem = ev.get(index, rec)?;
                    for &node in slots[..n].iter().rev().flatten() {
                        work.step()?;
                        let arg = ev
                            .ctx
                            .scoped_term(self.nodes[node].term)
                            .map_err(|_| IncompleteReason::ReconstructionLimit)?;
                        theorem = rec
                            .prove_forall_elim(theorem, arg)
                            .map_err(|e| e.reason())?;
                    }
                    for (source, path) in inputs {
                        work.step()?;
                        let mut premise = ev.get(source, rec)?;
                        if !path.unchanged() {
                            let eq = path.prove(self, &mut ev, rec, work)?;
                            premise = rec.prove_eq_mp(eq, premise).map_err(|e| e.reason())?;
                        }
                        theorem = rec
                            .prove_imp_elim(theorem, premise)
                            .map_err(|e| e.reason())?;
                    }
                    if !left.unchanged() {
                        let pf = left.prove(self, &mut ev, rec, work)?;
                        theorem = rec
                            .prove_trans_in(ev.ctx, pf, theorem)
                            .map_err(|e| e.reason())?;
                    }
                    if !right.unchanged() {
                        let pf = right.prove(self, &mut ev, rec, work)?;
                        let pf = rec.prove_symm_in(ev.ctx, pf).map_err(|e| e.reason())?;
                        theorem = rec
                            .prove_trans_in(ev.ctx, theorem, pf)
                            .map_err(|e| e.reason())?;
                    }
                    if flip {
                        theorem = rec.prove_symm_in(ev.ctx, theorem).map_err(|e| e.reason())?;
                    }
                    Ok(theorem)
                })?;
                if result.is_some() {
                    return Ok(result);
                }
            }
        }
        Ok(None)
    }
}
