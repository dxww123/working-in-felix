//! Try transporting a binary relation by the same term on both sides.
//! A candidate translation is built from the residual arguments of the
//! target. The engine separately proves the transport law, all guards,
//! and the two reductions. No algebraic property is inferred from names.
use super::*;
use CanonicalTerm as Term;

struct Relation<'a, G> {
    head: Option<&'a Term<G>>,
    op: &'a Term<G>,
    anchors: [&'a Term<G>; 2],
    tails: [&'a Term<G>; 2],
}

pub(in crate::engines::prop_inst) fn split<G>(
    t: &Term<G>,
) -> Option<(&Term<G>, &Term<G>, &Term<G>)> {
    let Term::App(f, y) = t else {
        return None;
    };
    let Term::App(h, x) = f.as_ref() else {
        return None;
    };
    Some((h, x, y))
}

fn relation<G: Eq>(t: &Term<G>) -> Option<Relation<'_, G>> {
    let (head, l, r) = if let Term::Eq(CoreType::Set, l, r) = t {
        (None, l.as_ref(), r.as_ref())
    } else {
        let (h, l, r) = split(t)?;
        (Some(h), l, r)
    };
    let (op, x, u) = split(l)?;
    let (op2, y, v) = split(r)?;
    (op == op2).then_some(Relation {
        head,
        op,
        anchors: [x, y],
        tails: [u, v],
    })
}

pub(in crate::engines::prop_inst) fn try_prove<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    let Term::Eq(CoreType::Prop, l, r) = problem.goal.term() else {
        return None;
    };
    let left = relation(l)?;
    let right = relation(r)?;
    if left.head != right.head
        || left.op != right.op
        || left.anchors != right.anchors
        || left.tails == right.tails
    {
        return None;
    }
    let mut slice = budget.with_work_cap((budget.remaining_work() / 2).min(1024));
    let before = slice.remaining_work();
    let mut trial = rec.clone();
    let ctx = problem.ctx;
    let proof = (|| {
        let l = ctx.scoped_term(l).ok()?;
        let r = ctx.scoped_term(r).ok()?;
        let ab = direction(ctx, &l, &left, &right, &mut slice, &mut trial)?;
        let ba = direction(ctx, &r, &right, &left, &mut slice, &mut trial)?;
        trial.prove_prop_eq_from_iff_in(ctx, l, r, ab, ba).ok()
    })();
    let spent = budget.settle(before, &slice);
    *work += spent;
    if proof.is_some() {
        *rec = trial;
    }
    proof
}

fn direction<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    given: &ScopedCheckedCore<G>,
    source: &Relation<'_, G>,
    target: &Relation<'_, G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let child = ctx.extend_hypothesis(given.clone());
    let mut s = Transport {
        ctx: &child,
        op: source.op,
        budget,
        rec,
    };
    let [x, y] = source.anchors;
    let [u, v] = source.tails;
    let [a, b] = target.tails;
    let addend = s.app(b, a);
    let first = s.reduce(x, u, b, a, false)?;
    let second = s.reduce(y, v, a, b, true)?;
    let conclusion = if let Some(head) = source.head {
        let p = s.app(&s.app(x, u), &addend);
        let q = s.app(&s.app(y, v), &addend);
        let goal = Term::app(Term::app(head.clone(), p), q);
        let transported = s.translate(&goal)?;
        let congruence = s.combine(head, first, second)?;
        s.rec.prove_eq_mp(congruence, transported).ok()?
    } else {
        let equality = s.rec.use_hypothesis_in(&child, 0).ok()?;
        let fixed = s.refl(&addend)?;
        let transported = s.combine(source.op, equality, fixed)?;
        let first = s.rec.prove_symm_in(&child, first).ok()?;
        let left = s.rec.prove_trans_in(&child, first, transported).ok()?;
        s.rec.prove_trans_in(&child, left, second).ok()?
    };
    s.rec.prove_imp_intro(given.clone(), conclusion).ok()
}

struct Transport<'a, 'b, G> {
    ctx: &'a ProofContext<G>,
    op: &'a Term<G>,
    rec: &'a mut ProofReconstructor<'b, G>,
    budget: &'a mut BudgetTracker,
}

impl<G: Clone + Ord> Transport<'_, '_, G> {
    /// A forward translation fixes every argument. A cancellation rule
    /// can have the same relation as its conclusion but leaves the common
    /// addend unconstrained. Guessing such an addend here grows the goal
    /// instead of applying the relation already in the local context.
    fn translate(&mut self, goal: &Term<G>) -> Option<BuiltProof<G>> {
        for (i, p) in self.rec.premises().iter().enumerate() {
            let mut t = p.fact.term();
            let mut arity = 0;
            let mut steps = 0;
            while let Term::Forall(_, body) | Term::Imp(_, body) = t {
                arity += usize::from(matches!(t, Term::Forall(..)));
                steps += 1;
                t = body;
            }
            if !matches!(t, Term::App(..)) || steps > 32 {
                continue;
            }
            if !self.budget.consume_work(1) {
                return None;
            }
            let mut slots = vec![None; arity];
            if !match_pattern(t, goal, arity, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut trial = self.rec.clone();
            let source = trial.use_premise_in(self.ctx, i).ok()?;
            let Some(proof) = backchain::apply(
                self.ctx,
                source,
                steps,
                args.into_iter(),
                self.budget,
                &mut trial,
                8,
            ) else {
                continue;
            };
            *self.rec = trial;
            return Some(proof);
        }
        None
    }

    fn app(&self, x: &Term<G>, y: &Term<G>) -> Term<G> {
        Term::app(Term::app(self.op.clone(), x.clone()), y.clone())
    }

    fn equation(&mut self, l: &Term<G>, r: Option<&Term<G>>) -> Option<BuiltProof<G>> {
        equation::step(self.ctx, self.rec, self.budget, l, r)
    }

    fn refl(&mut self, t: &Term<G>) -> Option<BuiltProof<G>> {
        self.rec.prove_refl(&self.ctx.scoped_term(t).ok()?).ok()
    }

    fn combine(
        &mut self,
        f: &Term<G>,
        left: BuiltProof<G>,
        right: BuiltProof<G>,
    ) -> Option<BuiltProof<G>> {
        let function = self.refl(f)?;
        let partial = self.rec.prove_cong_app(function, left).ok()?;
        self.rec.prove_cong_app(partial, right).ok()
    }

    /// Exhibit (x ⋆ u) ⋆ (b ⋆ a) = x ⋆ a when u ⋆ b reduces
    /// to an identity. The other side may require an explicit exchange.
    fn reduce(
        &mut self,
        x: &Term<G>,
        u: &Term<G>,
        b: &Term<G>,
        a: &Term<G>,
        swap: bool,
    ) -> Option<BuiltProof<G>> {
        let ub = self.app(u, b);
        let cancel = self.equation(&ub, None)?;
        let Term::Eq(_, _, e) = cancel.statement().term() else {
            return None;
        };
        let unit = self.equation(&self.app(e, a), Some(a))?;
        let fixed = self.refl(a)?;
        let contracted = self.combine(self.op, cancel, fixed)?;
        let contracted = self.rec.prove_trans_in(self.ctx, contracted, unit).ok()?;
        let ba = self.app(b, a);
        let inner = self.app(u, &ba);
        let turn = self.equation(&inner, Some(&self.app(&ub, a)))?;
        let contracted = self.rec.prove_trans_in(self.ctx, turn, contracted).ok()?;
        let fixed = self.refl(x)?;
        let tail = self.combine(self.op, fixed, contracted)?;
        let xu = self.app(x, u);
        let mut first = self.equation(&self.app(&xu, &ba), Some(&self.app(x, &inner)))?;
        if swap {
            let exchange = self.equation(&self.app(a, b), Some(&ba))?;
            let fixed = self.refl(&xu)?;
            let lifted = self.combine(self.op, fixed, exchange)?;
            first = self.rec.prove_trans_in(self.ctx, lifted, first).ok()?;
        }
        self.rec.prove_trans_in(self.ctx, first, tail).ok()
    }
}
