//! Infer parameter tuples only from observed applications and explicit
//! name definitions. Every instantiated equation is later proved again.
use super::*;
type Slots<G> = Vec<Option<Term<G>>>;

fn resolve<G: Clone>(t: &Term<G>, slots: &[Option<Term<G>>], depth: usize) -> Option<Term<G>> {
    if depth == 0 {
        return None;
    }
    match t {
        Bound(i) => slots.get(slots.len().checked_sub(i + 1)?)?.clone(),
        App(f, x) => Some(Term::app(
            resolve(f, slots, depth - 1)?,
            resolve(x, slots, depth - 1)?,
        )),
        Term::Global(_) | Term::Intrinsic(_) => Some(t.clone()),
        _ => None,
    }
}

impl<G: Clone + Ord> Store<'_, G> {
    pub(super) fn observe(&mut self, t: &Term<G>, depth: usize) {
        if depth == 0 {
            return;
        }
        match t {
            App(..) => {
                let (head, args) = t.application_spine();
                let set = self.index.entry((head.clone(), args.len())).or_default();
                if !set.insert(t.clone()) {
                    return;
                }
                for x in args {
                    self.observe(x, depth - 1)
                }
            }
            Eq(Set, a, b) | And(a, b) => {
                self.observe(a, depth - 1);
                self.observe(b, depth - 1);
            }
            _ => (),
        }
    }

    pub(super) fn rows(&self, rule: &Rule<'_, G>, b: &mut BudgetTracker) -> Option<Vec<Slots<G>>> {
        let n = rule.n;
        let mut rows = vec![vec![None; n]];
        let mut credit = 0;
        for _ in 0..2 {
            for guard in rule.inputs.iter().rev() {
                let Eq(Set, l, r) = guard else { continue };
                let (i, r) = match (l.as_ref(), r.as_ref()) {
                    (Bound(i), rhs @ App(..)) | (rhs @ App(..), Bound(i)) => (i, rhs),
                    _ => continue,
                };
                if prop_term_size_bounded(r, 128) >= 128 {
                    return None;
                }
                let k = n.checked_sub(i + 1)?;
                let (head, args) = r.application_spine();
                let pool = self.index.get(&(head.clone(), args.len()));
                let mut found = Vec::new();
                for mut row in rows {
                    b.prepay(1, &mut credit).then_some(())?;
                    if let Some(value) = resolve(r, &row, MAX_DEPTH) {
                        if let Some(key) = &row[k] {
                            if !self.local.compatible(key, &value, MAX_DEPTH) {
                                continue;
                            }
                        } else {
                            row[k] = Some(self.names.get(&value).cloned().unwrap_or(value));
                        }
                        found.push(row);
                        continue;
                    }
                    let before = found.len();
                    for term in pool.into_iter().flatten() {
                        b.prepay(2, &mut credit).then_some(())?;
                        if row[k]
                            .as_ref()
                            .is_some_and(|key| !self.local.compatible(key, term, MAX_DEPTH))
                        {
                            continue;
                        }
                        let mut next = row.clone();
                        if self.local.matches(r, term, &mut next, MAX_DEPTH) {
                            next[k] = Some(self.names.get(term).unwrap_or(term).clone());
                            if !found.contains(&next) {
                                found.push(next);
                            }
                            if found.len() > MAX_DEPTH {
                                return None;
                            }
                        }
                    }
                    if found.len() == before && !found.contains(&row) {
                        found.push(row);
                    }
                    if found.len() > MAX_DEPTH {
                        return None;
                    }
                }
                rows = found;
            }
        }
        Some(rows)
    }

    /// Fill parameters hidden in the arguments to an equation by joining
    /// only on previously established atomic outputs.
    pub(super) fn join(
        &self,
        rule: &Rule<'_, G>,
        parts: &[&Term<G>],
        b: &mut BudgetTracker,
    ) -> Option<Vec<Vec<Term<G>>>> {
        let Eq(Set, l, c) = rule.output else {
            return None;
        };
        let mut found = vec![];
        let mut credit = 0;
        for g in parts {
            let Eq(Set, x, y) = g else { continue };
            for (pattern, goal) in [(l, x), (c, y)] {
                for pf in &self.edges {
                    let Eq(Set, a, v) = pf.statement().term() else {
                        continue;
                    };
                    let alt = if a == goal {
                        v
                    } else if v == goal {
                        a
                    } else {
                        continue;
                    };
                    b.consume_work(1).then_some(())?;
                    let mut row = vec![None; rule.n];
                    if !match_pattern(pattern, alt, rule.n, 0, &mut row) {
                        continue;
                    }
                    if let Some(args) = row.clone().into_iter().collect::<Option<Vec<_>>>() {
                        if !found.contains(&args) {
                            found.push(args);
                        }
                        if found.len() > MAX_DEPTH {
                            return None;
                        }
                        continue;
                    }
                    for &guard in &rule.inputs {
                        for t in self.known.keys() {
                            if !matches!(t, App(..))
                                || t.application_spine().0 != guard.application_spine().0
                            {
                                continue;
                            }
                            b.prepay(1, &mut credit).then_some(())?;
                            let mut test = row.clone();
                            if match_pattern(guard, t, rule.n, 0, &mut test) {
                                if let Some(args) = test.into_iter().collect::<Option<Vec<_>>>() {
                                    if !found.contains(&args) {
                                        found.push(args)
                                    }
                                    if found.len() > MAX_DEPTH {
                                        return None;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Some(found)
    }
}
