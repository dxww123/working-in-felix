use super::*;

pub(super) fn at<'a, G: Clone + Ord>(
    ctx: &'a ProofContext<G>,
    guard: &Term<G>,
    b: &mut BudgetTracker,
    r: &ProofReconstructor<'_, G>,
) -> Option<Local<'a, G>> {
    let mut db = Local::projected(ctx, b)?;
    let arg = db.pool.find(guard)?;
    let head = guard.application_spine().0;
    db.apply_contracts(vec![(arg, head.clone())], None, b, r)?;
    for (i, p) in r.premises().iter().enumerate() {
        if matches!(p.fact.term(), And(..)) && prop_term_size_bounded(p.fact.term(), 1024) < 1024 {
            db.pool
                .insert(p.fact.term().clone(), FactOrigin::Premise(i))?;
        }
    }
    let mut db = Local::from_pool(ctx, b, false, db.pool)?;
    for id in 0..db.pool.facts.len() {
        let Forall(Set, body) = &db.pool.facts[id].term else {
            continue;
        };
        let Imp(g, _) = body.as_ref() else { continue };
        if felix_core::instantiate_canonical(&Bound(0), g) != *guard {
            continue;
        }
        b.consume_work(2).then_some(())?;
        let rule = felix_core::instantiate_canonical(&Bound(0), body);
        let Imp(_, out) = &rule else { return None };
        let out = out.as_ref().clone();
        let inst = db
            .pool
            .insert(rule, FactOrigin::ForallElim(id, vec![Bound(0)]))?;
        db.pool.insert(out, FactOrigin::ImpElim(inst, arg))?;
    }
    Local::from_pool(ctx, b, false, db.pool)
}

pub(super) fn close<G: Clone + Ord>(
    db: &mut Local<'_, G>,
    g: &Term<G>,
    b: &mut BudgetTracker,
    r: &mut ProofReconstructor<'_, G>,
    depth: usize,
) -> Option<BuiltProof<G>> {
    if depth == 0 || !b.consume_work(1) {
        return None;
    }
    if let Some(pf) = db.known(g, r) {
        return Some(pf);
    }
    if let And(x, y) = g {
        let left = close(db, x, b, r, depth - 1)?;
        let right = close(db, y, b, r, depth - 1)?;
        return r.prove_and_intro(left, right).ok();
    }
    let (value, set) = member(g)?;
    if let Some((rhs, _, _)) = db
        .equations
        .get(value)
        .and_then(|v| v.iter().find(|(t, _, rev)| !*rev && matches!(t, App(..))))
    {
        let other = Term::app(
            Term::app(Intrinsic(CoreIntrinsicTag::Member), rhs.clone()),
            set.clone(),
        );
        let mut trial = r.clone();
        if let Some(pf) = close(db, &other, b, &mut trial, depth - 1) {
            let eq = db.congruence(&other, g, &mut trial)?;
            let result = trial.prove_eq_mp(eq, pf).ok()?;
            *r = trial;
            return Some(result);
        }
        db.discard_cache();
    }
    for (i, p) in r.premises().iter().enumerate() {
        let (n, steps, out) = conclusion(p.fact.term());
        if n > MAX_DEPTH || steps <= n || steps > MAX_DEPTH * 2 || member(out).is_none() {
            continue;
        }
        b.consume_work(1).then_some(())?;
        let mut slots = vec![None; n];
        if !match_pattern(out, g, n, 0, &mut slots) {
            continue;
        }
        if slots.iter().any(Option::is_none) {
            // Evaluation hides the domain. The map itself is fixed by
            // the conclusion, so consider only its actual typing facts.
            let (_, body) = strip_foralls(p.fact.term());
            let Imp(input, _) = body else { continue };
            let Some((Bound(j), _)) = member(input) else {
                continue;
            };
            let Some(Some(name)) = n.checked_sub(j + 1).and_then(|k| slots.get(k)) else {
                continue;
            };
            let mut bound = None;
            b.consume_work(db.pool.facts.len().div_ceil(64))
                .then_some(())?;
            for fact in &db.pool.facts {
                if !matches!(member(&fact.term),Some((x,_)) if x==name) {
                    continue;
                }
                b.consume_work(1).then_some(())?;
                let mut trial = slots.clone();
                if match_pattern(input, &fact.term, n, 0, &mut trial)
                    && trial.iter().all(Option::is_some)
                {
                    bound = Some(trial);
                    break;
                }
            }
            let Some(bound) = bound else { continue };
            slots = bound;
        }
        let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let mut trial = r.clone();
        let src = trial.use_premise_in(db.ctx, i).ok()?;
        b.consume_work(steps).then_some(())?;
        if let Some(pf) =
            backchain::apply_with(db.ctx, src, steps, args.into_iter(), &mut trial, |t, r| {
                close(db, t, b, r, depth - 1)
            })
        {
            if pf.statement().term() == g {
                *r = trial;
                return Some(pf);
            }
        }
        db.discard_cache();
    }
    db.guard(g, b, r, 4)
}
