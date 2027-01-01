//! Two applications may differ from the desired ones by a common
//! translation. Expose the translated arguments and regroup only the
//! adjacent pair that needs to cancel. No arithmetic law is implicit.
use super::*;
use crate::engines::prop_inst::reassociate::{equation, transport::split};
use CoreType::Set;
use Term::{App, Eq, Forall, Imp};

pub(super) fn relevant<G: Clone + Ord>(problem: &SolverProblem<'_, G>) -> bool {
    let Eq(Set, l, r) = conclusion(problem.goal.term()).2 else {
        return false;
    };
    let (Some((f, App(_, x), App(p, u))), Some((g, App(_, y), App(q, v)))) = (split(l), split(r))
    else {
        return false;
    };
    let same_argument = matches!((u.as_ref(), v.as_ref()), (App(_, x), App(_, y)) if x == y);
    if f != g || p != q || x != y || !same_argument {
        return false;
    }
    let contracts = |a: &Term<G>, b: &Term<G>| {
        split(a).is_some_and(|(op, _, _)| op == f)
            && prop_term_size_bounded(a, 128) > prop_term_size_bounded(b, 128)
    };
    problem.premises.iter().take(MAX_RULES).any(|law| {
        matches!(conclusion(law.fact.term()).2, Eq(Set, a, b) if contracts(a,b) || contracts(b,a))
    })
}

pub(super) fn derive<G: Clone + Ord>(
    ctx: &ProofContext<G>,
    goal: &Term<G>,
    budget: &mut BudgetTracker,
    rec: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !budget.consume_work(1) {
        return None;
    }
    match goal {
        Forall(ty, body) => {
            let child = ctx.extend_binder(ty.clone());
            let pf = derive(&child, body, budget, rec, depth - 1)?;
            rec.prove_forall_intro_in(ctx, ty.clone(), pf).ok()
        }
        Imp(a, b) => {
            let hyp = ctx.scoped_term(a).ok()?;
            let child = ctx.extend_hypothesis(hyp.clone());
            let pf = derive(&child, b, budget, rec, depth - 1)?;
            rec.prove_imp_intro(hyp, pf).ok()
        }
        Eq(Set, l, r) => {
            let (op, x, y) = split(l)?;
            let (_, a, b) = split(r)?;
            let local = Local::new(ctx, budget)?;
            let mut proof = Calculation {
                local,
                op,
                budget,
                rec,
            };
            proof.regroup(x, y, a, b)
        }
        _ => None,
    }
}

struct Calculation<'a, 'ctx, 'p, G> {
    local: Local<'ctx, G>,
    op: &'a Term<G>,
    budget: &'a mut BudgetTracker,
    rec: &'a mut ProofReconstructor<'p, G>,
}

impl<G: Clone + Ord> Calculation<'_, '_, '_, G> {
    fn app(&self, x: &Term<G>, y: &Term<G>) -> Term<G> {
        Term::app(Term::app(self.op.clone(), x.clone()), y.clone())
    }
    fn refl(&mut self, x: &Term<G>) -> Option<BuiltProof<G>> {
        self.rec
            .prove_refl(&self.local.ctx.scoped_term(x).ok()?)
            .ok()
    }
    fn pair(&mut self, x: BuiltProof<G>, y: BuiltProof<G>) -> Option<BuiltProof<G>> {
        let op = self.refl(self.op)?;
        let f = self.rec.prove_cong_app(op, x).ok()?;
        self.rec.prove_cong_app(f, y).ok()
    }
    fn step(&mut self, a: &Term<G>, b: Option<&Term<G>>) -> Option<BuiltProof<G>> {
        equation::step_with(self.local.ctx, self.rec, self.budget, a, b, |g, b, r| {
            // A previous equation candidate may have rolled back its imports.
            self.local.discard_cache();
            self.local.input(g, b, r, MAX_DEPTH)
        })
    }
    fn trans(&mut self, p: BuiltProof<G>, q: BuiltProof<G>) -> Option<BuiltProof<G>> {
        self.rec.prove_trans_in(self.local.ctx, p, q).ok()
    }

    /// An explicit equation for the transformed value suffices.
    /// Otherwise lift the argument's equation through the unary function,
    /// then use a supplied rule for that function on a pair.
    fn image(&mut self, t: &Term<G>) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.local.direct(t, self.rec) {
            return Some(pf);
        }
        let App(f, x) = t else {
            return None;
        };
        let arg = self.local.direct(x, self.rec)?;
        let head = self.refl(f)?;
        let first = self.rec.prove_cong_app(head, arg).ok()?;
        let Eq(_, _, raw) = first.statement().term() else {
            return None;
        };
        let step = self
            .local
            .apply_at(raw, self.budget, self.rec, true, MAX_DEPTH)?;
        self.trans(first, step)
    }

    fn regroup(
        &mut self,
        x: &Term<G>,
        y: &Term<G>,
        a: &Term<G>,
        b: &Term<G>,
    ) -> Option<BuiltProof<G>> {
        let left = self.image(x)?;
        let right = self.image(y)?;
        let (Eq(_, _, l), Eq(_, _, r)) = (left.statement().term(), right.statement().term()) else {
            return None;
        };
        let (lop, base, c) = split(l)?;
        let (rop, u, v) = split(r)?;
        if lop != self.op || rop != self.op || base != a {
            return None;
        }
        let (tail, d) = if v == b {
            (right.clone(), u)
        } else if u == b {
            let swapped = self.app(v, u);
            let exchange = self.step(r, Some(&swapped))?;
            (self.trans(right.clone(), exchange)?, v)
        } else {
            return None;
        };
        let first = self.pair(left.clone(), tail)?;
        let Eq(_, _, value) = first.statement().term() else {
            return None;
        };
        let prefix = self.app(l, d);
        let aligned = self.app(&prefix, b);
        let bridge = self.step(value, Some(&aligned))?;
        let reduction = self.cancel(&prefix, a, c, d)?;
        let keep = self.refl(b)?;
        let last = self.pair(reduction, keep)?;
        let path = self.trans(first, bridge)?;
        self.trans(path, last)
    }

    fn cancel(
        &mut self,
        prefix: &Term<G>,
        a: &Term<G>,
        c: &Term<G>,
        d: &Term<G>,
    ) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.step(prefix, Some(a)) {
            return Some(pf);
        }
        let inner = self.app(c, d);
        let grouped = self.app(a, &inner);
        let step = self.step(prefix, Some(&grouped))?;
        let reduce = self.step(&inner, None)?;
        let keep = self.refl(a)?;
        let middle = self.pair(keep, reduce)?;
        let Eq(_, _, result) = middle.statement().term() else {
            return None;
        };
        let last = self.step(result, Some(a))?;
        let proof = self.trans(step, middle)?;
        self.trans(proof, last)
    }
}
