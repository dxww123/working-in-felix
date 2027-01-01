//! Bounded polynomial normalization for a ground disequality over unit equations.
//! Distributivity identifies the two operations, without looking at symbol names.
//! Each change to the goal must match BOTH sides of an actual input equality.
//! In particular, cancellation and sign changes are proved, never built in.

use super::super::{
    calculus::StepOrigin,
    term::FoSubst,
    unify::{match_borrowed, BorrowedSubst},
};
use super::*;

const MAX_STEPS: usize = 384;
const MAX_WEIGHT: usize = 256;
const MAX_INPUTS: usize = 48;

fn binary(t: &FoTerm) -> Option<(SymId, &FoTerm, &FoTerm)> {
    let FoTerm::App(f, args) = t else { return None };
    let [a, b] = args.as_slice() else { return None };
    Some((*f, a, b))
}

fn pair(f: SymId, t: &FoTerm) -> Option<(&FoTerm, &FoTerm)> {
    let (g, a, b) = binary(t)?;
    (f == g).then_some((a, b))
}

fn unary(t: &FoTerm) -> Option<(SymId, &FoTerm)> {
    let FoTerm::App(f, args) = t else { return None };
    let [x] = args.as_slice() else { return None };
    Some((*f, x))
}

fn app(f: SymId, x: &FoTerm, y: &FoTerm) -> FoTerm {
    FoTerm::app(f, [x.clone(), y.clone()])
}

fn child(path: &[usize], i: usize) -> Vec<usize> {
    let mut p = path.to_vec();
    p.push(i);
    p
}

fn directions(cl: &RawInputClause) -> Option<[(&FoTerm, &FoTerm); 2]> {
    let (true, a, b) = unit(cl)? else { return None };
    Some([(a, b), (b, a)])
}

#[derive(Clone, Copy)]
struct Operations {
    add: SymId,
    mul: SymId,
    // Which argument of multiplication can be distributed over addition.
    distributes: [bool; 2],
    square: Option<SymId>,
    group: Option<(SymId, SymId)>, // unary inverse and additive zero
}

fn distributive(a: &FoTerm, b: &FoTerm) -> Option<(SymId, SymId, usize)> {
    let (mul, x, y) = binary(a)?;
    let (add, u, v) = binary(b)?;
    if mul == add {
        return None;
    }
    let (l, r) = pair(mul, u)?;
    let (m, n) = pair(mul, v)?;
    for (i, xy, z, s, t, a, b) in [(0, x, y, l, m, r, n), (1, y, x, r, n, l, m)] {
        if let Some((p, q)) = pair(add, xy) {
            if matches!((p, q, z), (FoTerm::Var(_), FoTerm::Var(_), FoTerm::Var(_)))
                && p != q
                && q != z
                && p != z
                && (p, q, z, z) == (s, t, a, b)
            {
                return Some((add, mul, i));
            }
        }
    }
    None
}

impl Operations {
    fn detect(inputs: &[RawInputClause]) -> Option<Self> {
        let rules = || inputs.iter().filter_map(directions).flatten();
        let (add, mul, _) = rules().find_map(|(a, b)| distributive(a, b))?;
        let mut ops = Self {
            add,
            mul,
            distributes: [false; 2],
            square: None,
            group: None,
        };
        for (a, b) in rules() {
            if let Some((p, q, i)) = distributive(a, b) {
                if (add, mul) == (p, q) {
                    ops.distributes[i] = true;
                }
            }
            if let Some((sq, x @ FoTerm::Var(_))) = unary(a) {
                if pair(mul, b) == Some((x, x)) {
                    ops.square = Some(sq);
                }
            }
            if let Some((x, y)) = pair(add, a) {
                if let FoTerm::App(z, args) = b {
                    if args.is_empty() {
                        for (u, v) in [(x, y), (y, x)] {
                            if let Some((neg, t @ FoTerm::Var(_))) = unary(v) {
                                if t == u {
                                    ops.group = Some((neg, *z));
                                }
                            }
                        }
                    }
                }
            }
        }
        Some(ops)
    }

    // Keep the factor on the side supported by the available axiom.
    fn product(self, i: usize, factor: &FoTerm, other: &FoTerm) -> FoTerm {
        if i == 0 {
            app(self.mul, factor, other)
        } else {
            app(self.mul, other, factor)
        }
    }

    fn negative(self, term: &FoTerm) -> Option<&FoTerm> {
        let (f, x) = unary(term)?;
        (f == self.group?.0).then_some(x)
    }
}

// The current negative literal is always a descendant of the original goal.
// The only additional parents allowed are positive unit equations from inputs.
struct Proof<'a, 'b, 'c> {
    inputs: &'a [RawInputClause],
    ids: Vec<Option<ClauseId>>,
    ops: Operations,
    arena: ClauseArena,
    goal: ClauseId,
    terms: [FoTerm; 2],
    side: usize,
    steps: usize,
    meter: &'b mut Meter<'c>,
}

impl Proof<'_, '_, '_> {
    fn at(&self, path: &[usize]) -> Attempt<&FoTerm> {
        let mut term = &self.terms[self.side];
        for &i in path {
            let FoTerm::App(_, args) = term else {
                return Err(Miss::Unsupported);
            };
            term = args.get(i).ok_or(Miss::Unsupported)?;
        }
        Ok(term)
    }

    fn rewrite(&mut self, path: &[usize], to: FoTerm) -> Attempt<()> {
        if self.steps >= MAX_STEPS || to.weight() > MAX_WEIGHT {
            return Err(Miss::Capacity);
        }
        let from = self.at(path)?;
        let matched = self.inputs.iter().enumerate().find_map(|(slot, cl)| {
            for (i, (a, b)) in directions(cl)?.into_iter().enumerate() {
                let mut subst = BorrowedSubst::new();
                if match_borrowed(a, from, &[], &mut subst)
                    && match_borrowed(b, &to, &[], &mut subst)
                {
                    return Some((slot, i == 0, subst.to_owned_subst()));
                }
            }
            None
        });
        let (slot, lhs_to_rhs, matcher) = matched.ok_or(Miss::Unsupported)?;
        self.meter
            .visit(self.inputs.len() + self.terms[self.side].weight() + to.weight())?;
        self.meter.emit()?;
        self.steps += 1;
        let updated = self.terms[self.side]
            .replace_at(path, &to)
            .ok_or(Miss::Unsupported)?;
        if updated.weight() > MAX_WEIGHT {
            return Err(Miss::Oversize);
        }
        self.terms[self.side] = updated;
        let input = &self.inputs[slot];
        let eq_c = *self.ids[slot].get_or_insert_with(|| {
            self.arena.alloc(
                input.lits.clone(),
                StepOrigin::Input(input.meta.clone()),
                0,
                0,
            )
        });
        self.goal = self.arena.alloc(
            vec![FoLit {
                positive: false,
                atom: FoAtom::Eq(self.terms[0].clone(), self.terms[1].clone()),
            }],
            StepOrigin::Demodulation {
                eq_c,
                lhs_to_rhs,
                target_c: self.goal,
                target_lit: 0,
                arg_index: self.side,
                path: path.to_vec(),
                matcher,
            },
            0,
            0,
        );
        Ok(())
    }

    fn swap(&mut self, p: &[usize]) -> Attempt<()> {
        let (op, x, y) = binary(self.at(p)?).ok_or(Miss::Unsupported)?;
        self.rewrite(p, app(op, y, x))
    }

    fn associate(&mut self, p: &[usize], right: bool) -> Attempt<()> {
        let (op, a, b) = binary(self.at(p)?).ok_or(Miss::Unsupported)?;
        let (x, y) = pair(op, if right { a } else { b }).ok_or(Miss::Unsupported)?;
        self.rewrite(
            p,
            if right {
                app(op, x, &app(op, y, b))
            } else {
                app(op, &app(op, a, x), y)
            },
        )
    }

    fn group(&self) -> Attempt<(SymId, FoTerm)> {
        self.ops
            .group
            .map(|(n, z)| (n, FoTerm::constant(z)))
            .ok_or(Miss::Unsupported)
    }

    // A = 0*y. Replace A with (-A)+(A+A), factor the last two summands
    // back to (0+0)*y, then cancel. No annihilator axiom is assumed.
    fn zero_product(&mut self, p: &[usize], i: usize, y: &FoTerm) -> Attempt<()> {
        let (neg, z) = self.group()?;
        let add = self.ops.add;
        let a = self.at(p)?.clone();
        let na = FoTerm::app(neg, [a.clone()]);
        self.rewrite(p, app(add, &z, &a))?;
        let l = child(p, 0);
        let r = child(p, 1);
        self.rewrite(&l, app(add, &a, &na))?;
        self.swap(&l)?;
        self.associate(p, true)?;
        self.rewrite(&r, self.ops.product(i, &app(add, &z, &z), y))?;
        self.rewrite(&child(&r, i), z.clone())?;
        self.swap(p)?;
        self.rewrite(p, z)
    }

    // Given A = (-x)*y and B = x*y, expand A to (-B)+(B+A).
    // Distributivity and the previous construction reduce B+A to zero.
    fn signed_product(&mut self, p: &[usize], i: usize, x: &FoTerm, y: &FoTerm) -> Attempt<()> {
        let (neg, z) = self.group()?;
        let add = self.ops.add;
        let a = self.at(p)?.clone();
        let b = self.ops.product(i, x, y);
        let nb = FoTerm::app(neg, [b.clone()]);
        let nx = FoTerm::app(neg, [x.clone()]);
        let l = child(p, 0);
        let r = child(p, 1);
        self.rewrite(p, app(add, &z, &a))?;
        self.rewrite(&l, app(add, &b, &nb))?;
        self.swap(&l)?;
        self.associate(p, true)?;
        self.rewrite(&r, self.ops.product(i, &app(add, x, &nx), y))?;
        self.rewrite(&child(&r, i), z)?;
        self.zero_product(&r, i, y)?;
        self.swap(p)?;
        self.rewrite(p, nb)
    }

    fn double_negative(&mut self, p: &[usize], x: &FoTerm, neg_x: &FoTerm) -> Attempt<()> {
        let (_, z) = self.group()?;
        let add = self.ops.add;
        self.rewrite(p, app(add, &z, self.at(p)?))?;
        self.rewrite(&child(p, 0), app(add, x, neg_x))?;
        self.associate(p, true)?;
        self.rewrite(&child(p, 1), z)?;
        self.swap(p)?;
        self.rewrite(p, x.clone())
    }

    fn reduce(&mut self, p: &[usize]) -> Attempt<bool> {
        self.meter.visit(1)?;
        if p.len() > 64 {
            return Err(Miss::Oversize);
        }
        let ops = self.ops;
        let Operations { add, mul, .. } = ops;
        let t = self.at(p)?.clone();
        if let Some((f, x)) = unary(&t) {
            if Some(f) == ops.square {
                self.rewrite(p, app(mul, x, x))?;
                return Ok(true);
            }
            if ops.negative(&t).is_some() {
                if self.reduce(&child(p, 0))? {
                    return Ok(true);
                }
                if let Some(y) = ops.negative(x) {
                    self.double_negative(p, y, x)?;
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        let Some((f, x, y)) = binary(&t) else {
            return Ok(false);
        };
        if f != add && f != mul {
            return Ok(false);
        }
        if self.reduce(&child(p, 0))? || self.reduce(&child(p, 1))? {
            return Ok(true);
        }
        if f == mul {
            // Try a supported orientation first. With two sums and only
            // right distributivity, swapping the factors would never stop.
            let factors = [(0, x, y), (1, y, x)];
            for (i, a, b) in factors {
                if ops.distributes[i] {
                    if let Some((u, v)) = pair(add, a) {
                        let prod = |t| ops.product(i, t, b);
                        self.rewrite(p, app(add, &prod(u), &prod(v)))?;
                        return Ok(true);
                    }
                }
            }
            if pair(add, x).is_some() || pair(add, y).is_some() {
                self.swap(p)?;
                return Ok(true);
            }
            if let Some((_, z)) = ops.group {
                let zero = FoTerm::constant(z);
                for (i, a, b) in factors {
                    if ops.distributes[i] {
                        if *a == zero {
                            self.zero_product(p, i, b)?;
                            return Ok(true);
                        }
                        if let Some(u) = ops.negative(a) {
                            self.signed_product(p, i, u, b)?;
                            return Ok(true);
                        }
                    }
                }
                if *x == zero
                    || *y == zero
                    || ops.negative(x).is_some()
                    || ops.negative(y).is_some()
                {
                    self.swap(p)?;
                    return Ok(true);
                }
            }
        } else if let Some((_, z)) = ops.group {
            let zero = FoTerm::constant(z);
            if *x == zero || *y == zero {
                if *x != zero {
                    self.swap(p)?;
                }
                self.rewrite(p, if *x == zero { y.clone() } else { x.clone() })?;
                return Ok(true);
            }
        }
        // Right-associate each operation. Adjacent exchanges need only
        // associativity and commutativity, even under an arbitrary context.
        if pair(f, x).is_some() {
            self.associate(p, true)?;
            return Ok(true);
        }
        let tail = pair(f, y);
        let next = tail.map_or(y, |(a, _)| a);
        let opposite = f == add && (ops.negative(x) == Some(next) || ops.negative(next) == Some(x));
        if !opposite && ops.negative(x).unwrap_or(x) <= ops.negative(next).unwrap_or(next) {
            return Ok(false);
        }
        let pos = if tail.is_some() {
            self.associate(p, false)?;
            child(p, 0)
        } else {
            p.to_vec()
        };
        if opposite {
            if ops.negative(x) == Some(next) {
                self.swap(&pos)?;
            }
            self.rewrite(&pos, self.group()?.1)?;
        } else {
            self.swap(&pos)?;
            if tail.is_some() {
                self.associate(p, true)?;
            }
        }
        Ok(true)
    }
}

pub(super) fn normalize(
    inputs: &[RawInputClause],
    slot: usize,
    left: &FoTerm,
    right: &FoTerm,
    meter: &mut Meter<'_>,
) -> Attempt<(ClauseArena, ClauseId)> {
    if inputs.len() > MAX_INPUTS {
        return Err(Miss::Unsupported);
    }
    let ops = Operations::detect(inputs).ok_or(Miss::Unsupported)?;
    meter.visit(inputs.len())?;
    let mut arena = ClauseArena::new();
    let goal = arena.alloc(
        inputs[slot].lits.clone(),
        StepOrigin::Input(inputs[slot].meta.clone()),
        0,
        0,
    );
    let mut proof = Proof {
        inputs,
        ids: vec![None; inputs.len()],
        ops,
        arena,
        goal,
        terms: [left.clone(), right.clone()],
        side: 0,
        steps: 0,
        meter,
    };
    for i in 0..2 {
        proof.side = i;
        while proof.reduce(&[])? {}
    }
    if proof.terms[0] != proof.terms[1] {
        return Err(Miss::FixedPoint);
    }
    proof.meter.emit()?;
    let empty = proof.arena.alloc(
        vec![],
        StepOrigin::EqualityResolution {
            parent: proof.goal,
            lit: 0,
            mgu: FoSubst::new(),
        },
        0,
        0,
    );
    Ok((proof.arena, empty))
}
