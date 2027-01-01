//! Combine guarded theorem outputs through explicit named definitions.
//! Resolve the names first, then check the instantiated guards before
//! admitting any outputs. Derived equalities are used in both directions.
use super::*;
use CoreType::{Prop, Set};
use Term::{And, App, Bound, Eq, Forall, Imp};
mod infer;
#[cfg(test)]
mod tests;

struct Rule<'a, G> {
    index: usize,
    n: usize,
    inputs: Vec<&'a Term<G>>,
    output: &'a Term<G>,
}

fn parse<G: Clone + Ord>(index: usize, mut body: &Term<G>) -> Option<Rule<'_, G>> {
    let mut n = 0;
    while let Forall(Set, y) = body {
        body = y;
        n += 1;
        if n > MAX_DEPTH {
            return None;
        }
    }
    let mut inputs = vec![];
    while let Imp(g, y) = body {
        inputs.push(g.as_ref());
        body = y;
        if inputs.len() > MAX_DEPTH {
            return None;
        }
    }
    if inputs.is_empty() || n == 0 || backchain::conjuncts(body).is_none() {
        return None;
    }
    Some(Rule {
        index,
        n,
        inputs,
        output: body,
    })
}

struct Store<'a, G> {
    local: Local<'a, G>,
    names: BTreeMap<Term<G>, Term<G>>,
    index: BTreeMap<(Term<G>, usize), BTreeSet<Term<G>>>,
    known: BTreeMap<Term<G>, BuiltProof<G>>,
    edges: Vec<BuiltProof<G>>,
}

pub(in super::super) fn try_prove<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    work: &mut usize,
) -> Option<BuiltProof<G>> {
    if !matches!(p.goal.term(), And(..))
        || p.ctx.hypotheses().len() > 128
        || !(4..=MAX_RULES).contains(&p.premises.len())
    {
        return None;
    }
    let parts = backchain::conjuncts(p.goal.term())?;
    if parts.len() < 4 || !parts.iter().any(|t| matches!(t, Eq(Set, ..))) {
        return None;
    }
    let rules: Vec<_> = p
        .premises
        .iter()
        .enumerate()
        .filter_map(|(i, pr)| parse(i, pr.fact.term()))
        .collect();
    let has = |f: fn(&Term<G>) -> bool| rules.iter().any(|rule| f(rule.output));
    if !has(|t| matches!(t,Eq(Prop,_,y) if matches!(y.as_ref(),And(..))))
        || !has(|t| matches!(t, Eq(Set, ..)))
        || rules
            .iter()
            .filter(|rule| {
                matches!(rule.output, And(..))
                    && rule.inputs.iter().any(|g| matches!(g, Eq(Set, ..)))
            })
            .count()
            < 2
    {
        return None;
    }
    // The conjunction shares intermediate proofs. Keep a reserve for
    // ordinary projection if any required link fails.
    let cap = (b.remaining_work() - b.remaining_work().div_ceil(8)).min(1024);
    let mut slice = b.with_work_cap(cap);
    let mut trial = r.clone();
    let pf = solve(p, &rules, &parts, &mut slice, &mut trial);
    *work += b.settle(cap, &slice);
    if pf.is_some() {
        *r = trial
    }
    pf
}

fn solve<G: Clone + Ord>(
    p: &SolverProblem<'_, G>,
    rules: &[Rule<'_, G>],
    parts: &[&Term<G>],
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
) -> Option<BuiltProof<G>> {
    let ctx = p.ctx;
    b.consume_work(ctx.hypotheses().len() + p.premises.len())
        .then_some(())?;
    let size = prop_term_size_bounded(p.goal.term(), 512);
    if size >= 512 || !b.consume_work(size.div_ceil(16)) {
        return None;
    }
    let mut db = Store {
        local: Local::projected(ctx, b)?,
        names: BTreeMap::new(),
        index: BTreeMap::new(),
        known: BTreeMap::new(),
        edges: vec![],
    };
    for h in ctx.hypotheses() {
        let Eq(Set, a, c) = h.term() else { continue };
        for (k, v) in [(a, c), (c, a)] {
            if matches!(k.as_ref(), Bound(_)) && matches!(v.as_ref(), App(..)) {
                db.names.insert(v.as_ref().clone(), k.as_ref().clone());
                db.observe(v, 1);
            }
        }
    }
    db.observe(p.goal.term(), MAX_DEPTH);
    // Instantiate definition guards against ground names and applications.
    // A missing premise can become available from another rule in this pass.
    let mut pending = vec![];
    for rule in rules.iter().filter(|x| matches!(x.output, And(..))) {
        let rows = db.rows(rule, b)?;
        for row in rows {
            if let Some(args) = row.into_iter().collect::<Option<Vec<_>>>() {
                pending.push((rule, args));
            }
        }
    }
    for _ in 0..3 {
        let before = pending.len();
        let mut remaining = vec![];
        for (rule, args) in pending {
            if b.remaining_work() == 0 {
                return None;
            }
            let Some(proof) = db.apply(rule, &args, b, r) else {
                remaining.push((rule, args));
                continue;
            };
            db.save(proof, b, r)?;
        }
        pending = remaining;
        if before == pending.len() {
            break;
        }
    }
    // Demand only projections needed by the remaining equation. Trying
    // every pair of values here would create a Cartesian product.
    for rule in rules {
        let Eq(Set, l, c) = rule.output else { continue };
        let rows = db.join(rule, parts, b)?;
        for args in rows {
            b.consume_work(1).then_some(())?;
            let a = instantiate_many(l, &args);
            let y = instantiate_many(c, &args);
            let reaches = |g: &&Term<G>| {
                let Eq(Set, x, z) = g else { return false };
                db.linkable(x, &a, MAX_DEPTH) && db.linkable(z, &y, MAX_DEPTH)
            };
            if !parts.iter().any(reaches) {
                continue;
            }
            for input in &rule.inputs {
                let needed = instantiate_many(input, &args);
                if db.known.contains_key(&needed) {
                    continue;
                }
                db.project(&needed, rules, b, r)?;
            }
            if let Some(pf) = db.apply(rule, &args, b, r) {
                db.save(pf, b, r)?;
                break;
            }
        }
    }
    db.goal(p.goal.term(), b, r, MAX_DEPTH)
}

impl<G: Clone + Ord> Store<'_, G> {
    fn project(
        &mut self,
        needed: &Term<G>,
        rules: &[Rule<'_, G>],
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<()> {
        if let Some(pf) = self.atom(needed, r) {
            self.known.insert(needed.clone(), pf);
            return Some(());
        }
        for rule in rules {
            let Eq(Prop, l, c) = rule.output else {
                continue;
            };
            if !matches!(c.as_ref(), And(..)) {
                continue;
            }
            for row in self.rows(rule, b)? {
                for part in backchain::conjuncts(c)? {
                    if !matches!(part, App(..)) {
                        continue;
                    }
                    b.consume_work(1).then_some(())?;
                    let mut next = row.clone();
                    if !match_pattern(part, needed, rule.n, 0, &mut next) {
                        continue;
                    }
                    let Some(args) = next.into_iter().collect::<Option<Vec<_>>>() else {
                        continue;
                    };
                    let from = instantiate_many(l, &args);
                    let Some(input) = self.atom(&from, r) else {
                        continue;
                    };
                    let Some(proof) = self.apply(rule, &args, b, r) else {
                        continue;
                    };
                    self.save(r.prove_eq_mp(proof, input).ok()?, b, r)?;
                    return Some(());
                }
            }
        }
        None
    }
    /// The guarded local law may expose the requested predicate as one of
    /// many conjuncts. Only specialize at a value fixed by this application.
    fn from_local(
        &mut self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        let App(f, _) = t else { return None };
        let mut credit = 0;
        for (i, h) in self.local.ctx.hypotheses().iter().enumerate() {
            let Forall(Set, y) = h.term() else { continue };
            let Imp(g, out) = y.as_ref() else { continue };
            if !matches!(out.as_ref(), And(..)) {
                continue;
            }
            for part in backchain::conjuncts(out)? {
                let App(fun, _) = part else { continue };
                b.prepay(2, &mut credit).then_some(())?;
                let mut slots = [None];
                if !match_pattern(fun, f, 1, 0, &mut slots) {
                    continue;
                }
                let Some(arg) = slots[0].take() else { continue };
                let value = felix_core::instantiate_canonical(&arg, part);
                if !self.local.compatible(&value, t, MAX_DEPTH) {
                    continue;
                }
                b.consume_work(3).then_some(())?;
                let Some(guard) = self
                    .local
                    .known(&felix_core::instantiate_canonical(&arg, g), r)
                else {
                    continue;
                };
                let ctx = self.local.ctx;
                let h = r.use_hypothesis_in(ctx, i).ok()?;
                let law = r.prove_forall_elim(h, ctx.scoped_term(&arg).ok()?).ok()?;
                let bundle = r.prove_imp_elim(law, guard).ok()?;
                let pf = backchain::project(ctx, bundle, &value, r)?;
                let change = self.local.congruence(&value, t, r)?;
                return r.prove_eq_mp(change, pf).ok();
            }
        }
        None
    }
    /// Only completed instances are allowed to populate the proof table.
    fn apply(
        &mut self,
        rule: &Rule<'_, G>,
        args: &[Term<G>],
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<BuiltProof<G>> {
        b.consume_work(args.len()).then_some(())?;
        let mark = r.checkpoint();
        let src = r.use_premise_in(self.local.ctx, rule.index).ok()?;
        let mut facts = vec![];
        let proof = backchain::apply_with(
            self.local.ctx,
            src,
            rule.n + rule.inputs.len(),
            args.iter().cloned(),
            r,
            |g, r| {
                b.consume_work(1).then_some(())?;
                let pf = self.atom(g, r).or_else(|| self.from_local(g, b, r));
                let pf = pf?;
                facts.push((g.clone(), pf.clone()));
                Some(pf)
            },
        );
        if proof.is_none() {
            self.local.discard_cache();
            r.rollback(mark)
        } else {
            self.known.extend(facts)
        }
        proof
    }
    fn save(
        &mut self,
        pf: BuiltProof<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
    ) -> Option<()> {
        b.consume_work(1).then_some(())?;
        let t = pf.statement().term();
        if let And(..) = t {
            self.save(r.prove_and_left(pf.clone()).ok()?, b, r)?;
            return self.save(r.prove_and_right(pf).ok()?, b, r);
        }
        if let Eq(Set, l, y) = t {
            self.observe(l, 1);
            self.observe(y, 1);
            self.edges.push(pf.clone());
        }
        self.known.insert(t.clone(), pf);
        Some(())
    }
    /// At most one derived equality per argument. Never infer equality
    /// of the inputs from equality of two applications.
    fn linkable(&self, a: &Term<G>, c: &Term<G>, depth: usize) -> bool {
        if self.local.compatible(a, c, MAX_DEPTH) {
            return true;
        }
        if depth == 0 {
            return false;
        }
        if self.edge(a, c).is_some() {
            return true;
        }
        matches!((a,c),(App(f,x),App(g,y)) if self.linkable(f,g,depth-1)&&self.linkable(x,y,depth-1))
    }
    fn edge(&self, a: &Term<G>, c: &Term<G>) -> Option<(BuiltProof<G>, bool)> {
        self.edges.iter().find_map(|pf| {
            let Eq(Set, l, r) = pf.statement().term() else {
                return None;
            };
            if a == l.as_ref() && c == r.as_ref() {
                Some((pf.clone(), false))
            } else if c == l.as_ref() && a == r.as_ref() {
                Some((pf.clone(), true))
            } else {
                None
            }
        })
    }
    fn link(
        &mut self,
        a: &Term<G>,
        c: &Term<G>,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if self.local.compatible(a, c, MAX_DEPTH) {
            return self.local.congruence(a, c, r);
        }
        if depth == 0 {
            return None;
        }
        if let Some((pf, flip)) = self.edge(a, c) {
            return if flip {
                r.prove_symm_in(self.local.ctx, pf).ok()
            } else {
                Some(pf)
            };
        }
        let (App(f, x), App(g, y)) = (a, c) else {
            return None;
        };
        let left = self.link(f, g, r, depth - 1)?;
        let right = self.link(x, y, r, depth - 1)?;
        r.prove_cong_app(left, right).ok()
    }
    fn atom(&mut self, t: &Term<G>, r: &mut ProofReconstructor<'_, G>) -> Option<BuiltProof<G>> {
        if let Some(pf) = self.known.get(t) {
            return Some(pf.clone());
        }
        if let Eq(Set, x, y) = t {
            return self.link(x, y, r, MAX_DEPTH);
        }
        if let Some(pf) = self.local.known(t, r) {
            return Some(pf);
        }
        let (input, source) = self
            .known
            .iter()
            .find(|(x, _)| matches!(x, App(..)) && self.linkable(x, t, MAX_DEPTH))
            .map(|(x, p)| (x.clone(), p.clone()))?;
        let change = self.link(&input, t, r, MAX_DEPTH)?;
        r.prove_eq_mp(change, source).ok()
    }
    fn goal(
        &mut self,
        t: &Term<G>,
        b: &mut BudgetTracker,
        r: &mut ProofReconstructor<'_, G>,
        depth: usize,
    ) -> Option<BuiltProof<G>> {
        if depth == 0 || !b.consume_work(1) {
            return None;
        }
        if let And(l, c) = t {
            let left = self.goal(l, b, r, depth - 1)?;
            let right = self.goal(c, b, r, depth - 1)?;
            return r.prove_and_intro(left, right).ok();
        }
        if let Eq(Set, l, c) = t {
            for pf in self.edges.clone() {
                let Eq(Set, x, y) = pf.statement().term() else {
                    continue;
                };
                if !self.linkable(l, x, MAX_DEPTH) || !self.linkable(c, y, MAX_DEPTH) {
                    continue;
                }
                let before = self.link(l, x, r, MAX_DEPTH)?;
                let after = self.link(y, c, r, MAX_DEPTH)?;
                let first = r.prove_trans_in(self.local.ctx, before, pf).ok()?;
                return r.prove_trans_in(self.local.ctx, first, after).ok();
            }
        }
        self.atom(t, r)
    }
}
