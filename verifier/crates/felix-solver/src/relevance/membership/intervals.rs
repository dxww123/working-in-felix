//! For R(a,b) ∧ R(b,c), project onto the common pointwise descriptions
//! of a,b,c. Select the original hypotheses, never their syntactic
//! instances: the prover must justify each specialization and guard.
use super::*;
use felix_core::instantiate_canonical;

fn applications<'a, G: Clone + Ord>(
    terms: &[&'a Term<G>],
    scan: &mut BudgetTracker,
) -> Option<BTreeSet<&'a Term<G>>> {
    let mut result = BTreeSet::new();
    let mut pending = terms.to_vec();
    while let Some(t) = pending.pop() {
        if !scan.consume_work(1) {
            return None;
        }
        if let App(f, x) = t {
            if result.insert(t) {
                pending.extend([f.as_ref(), x.as_ref()]);
            }
        }
    }
    Some(result)
}

fn description<G: Clone + Ord>(t: &Term<G>, name: &Term<G>) -> bool {
    let Forall(Set, b) = t else {
        return false;
    };
    matches!(b.as_ref(),Eq(Prop,l,_) if matches!(l.as_ref(),App(_,s) if s.as_ref()==&felix_core::shift_canonical(1,0,name)))
}

pub(super) fn select<G: Clone + Ord>(
    problem: &SolverProblem<'_, G>,
    scan: &mut BudgetTracker,
) -> Option<links::Slice> {
    let And(l, r) = problem.goal.term() else {
        return None;
    };
    let (op, first) = l.application_spine();
    let (other, second) = r.application_spine();
    let ([a, b], [x, c]) = (first.as_slice(), second.as_slice()) else {
        return None;
    };
    if !matches!(op, Global(_)) || op != other || b != x {
        return None;
    }
    let terms = applications(&[a, b, c], scan)?;
    if terms.is_empty() {
        return None;
    }
    let mut visible = BTreeSet::new();
    for p in problem.premises {
        if !matches!(p.source, PremiseSource::Imported) {
            continue;
        }
        let cap = scan.remaining_work() as u64;
        let (globals, left) = counted_canonical_globals(cap, p.fact.term());
        scan.deduct((cap - left) as usize);
        visible.extend(globals.ok()?);
    }
    let hyps = problem.ctx.hypotheses();
    let mut vars = variables(problem.goal.term(), 0, scan)?;
    let mut indices = Vars::new();
    let mut pointwise = false;
    for (i, h) in hyps.iter().enumerate() {
        if !scan.consume_work(1) {
            return None;
        }
        let t = h.term();
        if term_has_ho(problem.ctx, t) {
            continue;
        }
        match t {
            Eq(Set, name, value)
                if matches!(name.as_ref(), Bound(_))
                    && (terms.contains(value.as_ref())
                        || ([*a, *b, *c].contains(&name.as_ref())
                            && super::visible(&visible, value))) =>
            {
                indices.insert(i);
                vars.extend(variables(t, 0, scan)?);
            }
            Forall(Set, _) if [a, b, c].iter().any(|name| description(t, name)) => {
                indices.insert(i);
                vars.extend(variables(t, 0, scan)?);
            }
            Forall(Set, body) => {
                let Imp(guard, out) = body.as_ref() else {
                    continue;
                };
                if matches!(out.as_ref(),And(p,q) if p.application_spine().0==op && q.application_spine().0==op)
                {
                    indices.insert(i);
                    vars.extend(variables(t, 0, scan)?);
                    pointwise = true;
                    continue;
                }
                if !matches!(out.as_ref(), And(..) | Forall(..))
                    || !matches!(guard.as_ref(), App(..))
                {
                    continue;
                }
                for &v in &variables(problem.goal.term(), 0, scan)? {
                    if !scan.consume_work(1) {
                        return None;
                    }
                    let input = instantiate_canonical(&Bound(v), guard);
                    let Some(j) = hyps.iter().position(|h| h.term() == &input) else {
                        continue;
                    };
                    let result = instantiate_canonical(&Bound(v), out);
                    let atoms = match &result {
                        And(p, q) => vec![p.as_ref(), q.as_ref()],
                        _ => vec![&result],
                    };
                    let mut found = false;
                    for atom in atoms {
                        if [a, b, c].iter().any(|name| description(atom, name)) {
                            found = true;
                            break;
                        }
                        let sides = match atom {
                            Eq(Set, p, q) => vec![p.as_ref(), q.as_ref()],
                            App(..) => atom.application_spine().1,
                            _ => continue,
                        };
                        if sides.iter().any(|&p| terms.contains(p)) {
                            found = true;
                            break;
                        }
                    }
                    if found {
                        indices.extend([i, j]);
                        vars.extend(variables(t, 0, scan)?);
                        pointwise = true;
                        break;
                    }
                }
            }
            _ => {}
        }
    }
    if !pointwise {
        return None;
    }
    for (i, h) in hyps.iter().enumerate() {
        if !scan.consume_work(1) {
            return None;
        }
        if indices.contains(&i) || term_has_ho(problem.ctx, h.term()) {
            continue;
        }
        let relevant = match h.term() {
            App(_, set) if matches!(h.term().application_spine().0, Intrinsic(Tag::Member)) => {
                super::visible(&visible, set)
            }
            App(..) => super::visible(&visible, h.term()) && h.term().application_spine().0 != op,
            And(a, _) => matches!(a.as_ref(),App(_,set) if super::visible(&visible,set)),
            Eq(Set, name, app) => {
                matches!(name.as_ref(), Bound(_)) && matches!(app.as_ref(), App(..))
            }
            _ => false,
        };
        if relevant && variables(h.term(), 0, scan)?.is_subset(&vars) {
            indices.insert(i);
        }
    }
    (indices.len() < hyps.len() && indices.len() <= 16).then(|| links::Slice {
        indices: indices.into_iter().collect(),
        primitive: false,
        cap: 32768,
    })
}
