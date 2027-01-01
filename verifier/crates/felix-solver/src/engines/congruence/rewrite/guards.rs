//! Lightweight Horn reasoning for conditional rewrite rules. Conjunctions
//! are traversed as DAGs. Recursion is limited to backward rule depth.
use super::*;

pub(super) struct GuardProver<G> {
    pub rules: Vec<HornGuardRule<G>>,
    proved: BTreeMap<CanonicalTerm<G>, GuardProof<G>>,
    failed: BTreeSet<CanonicalTerm<G>>,
}

type Known<'a, G> = (&'a CanonicalTerm<G>, &'a GuardProof<G>);

impl<G: Clone + Ord> GuardProver<G> {
    pub fn new(
        rules: Vec<HornGuardRule<G>>,
        proved: BTreeMap<CanonicalTerm<G>, GuardProof<G>>,
        work: &mut Work<'_>,
    ) -> Search<Self> {
        let mut gp = Self {
            rules,
            proved,
            failed: BTreeSet::new(),
        };
        gp.forward(work)?;
        Ok(gp)
    }

    fn forward(&mut self, work: &mut Work<'_>) -> Search<()> {
        for _ in 0..3 {
            if self.proved.len() >= MAX_RW_GUARD_CACHE || self.proved.is_empty() {
                break;
            }
            let mut added = BTreeMap::new();
            for (index, rule) in self.rules.iter().enumerate() {
                work.visit(1)?;
                if !rule.forward_ok {
                    continue;
                }
                let mut attempts = 0;
                for first in &self.proved {
                    if attempts >= 128 || self.proved.len() + added.len() >= MAX_RW_GUARD_CACHE {
                        break;
                    }
                    let mut subst = vec![None; rule.num_binders];
                    if !matches(&rule.guards[0], first.0, rule.num_binders, &mut subst, work)? {
                        continue;
                    }
                    if rule.guards.len() == 1 {
                        self.add(index, subst, first, None, &mut added, work)?;
                    } else {
                        for second in &self.proved {
                            attempts += 1;
                            if attempts >= 128
                                || self.proved.len() + added.len() >= MAX_RW_GUARD_CACHE
                            {
                                break;
                            }
                            let mut next = subst.clone();
                            if matches(
                                &rule.guards[1],
                                second.0,
                                rule.num_binders,
                                &mut next,
                                work,
                            )? {
                                self.add(index, next, first, Some(second), &mut added, work)?;
                            }
                        }
                    }
                }
            }
            if added.is_empty() {
                break;
            }
            self.proved.extend(added);
        }
        Ok(())
    }

    fn add(
        &self,
        index: usize,
        subst: Vec<Option<CanonicalTerm<G>>>,
        first: Known<'_, G>,
        second: Option<Known<'_, G>>,
        added: &mut BTreeMap<CanonicalTerm<G>, GuardProof<G>>,
        work: &mut Work<'_>,
    ) -> Search<()> {
        let Some(bound) = subst.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(());
        };
        let rule = &self.rules[index];
        let head = instantiate(&rule.head, rule.num_binders, &bound, work)?;
        if rw_term_size(&head) <= 16 && !self.proved.contains_key(&head) {
            added.entry(head).or_insert_with(|| {
                Arc::new(Guard::Rule {
                    rule_idx: index,
                    subst: bound,
                    subproofs: std::iter::once(first)
                        .chain(second)
                        .map(|(_, pf)| pf.clone())
                        .collect(),
                })
            });
        }
        Ok(())
    }

    pub fn prove(
        &mut self,
        target: &CanonicalTerm<G>,
        depth: usize,
        work: &mut Work<'_>,
    ) -> Search<Option<GuardProof<G>>> {
        let mut todo = vec![(target, false)];
        let mut memo = HashMap::<_, GuardProof<G>>::new();
        while let Some((t, finish)) = todo.pop() {
            let ptr = std::ptr::from_ref(t);
            if memo.contains_key(&ptr) {
                continue;
            }
            work.visit(1)?;
            let proof = if let CanonicalTerm::And(a, b) = t {
                if !finish {
                    todo.extend([(t, true), (b.as_ref(), false), (a.as_ref(), false)]);
                    continue;
                }
                let left = memo[&std::ptr::from_ref(a.as_ref())].clone();
                let right = memo[&std::ptr::from_ref(b.as_ref())].clone();
                Arc::new(Guard::AndIntro(left, right))
            } else if let Some(pf) = self.prove_atom(t, depth, work)? {
                pf
            } else {
                return Ok(None);
            };
            memo.insert(ptr, proof);
        }
        Ok(memo.remove(&std::ptr::from_ref(target)))
    }

    fn prove_atom(
        &mut self,
        target: &CanonicalTerm<G>,
        depth: usize,
        work: &mut Work<'_>,
    ) -> Search<Option<GuardProof<G>>> {
        if let Some(pf) = self.proved.get(target) {
            return Ok(Some(pf.clone()));
        }
        if let CanonicalTerm::Eq(CoreType::Set, l, r) = target {
            if l == r {
                return Ok(Some(Arc::new(Guard::Refl(l.as_ref().clone()))));
            }
        }
        if depth == 0 || self.failed.contains(target) {
            return Ok(None);
        }
        'rule: for index in 0..self.rules.len() {
            work.visit(1)?;
            let rule = &self.rules[index];
            if !rule.backward_ok {
                continue;
            }
            let mut subst = vec![None; rule.num_binders];
            if !matches(&rule.head, target, rule.num_binders, &mut subst, work)? {
                continue;
            }
            let Some(bound) = subst.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let mut subproofs = Vec::with_capacity(rule.guards.len());
            for i in 0..rule.guards.len() {
                let rule = &self.rules[index];
                let sub = instantiate(&rule.guards[i], rule.num_binders, &bound, work)?;
                if sub == *target {
                    continue 'rule;
                }
                let Some(pf) = self.prove(&sub, depth - 1, work)? else {
                    continue 'rule;
                };
                subproofs.push(pf);
            }
            let pf = Arc::new(Guard::Rule {
                rule_idx: index,
                subst: bound,
                subproofs,
            });
            if self.proved.len() < MAX_RW_GUARD_CACHE * 2 {
                self.proved.insert(target.clone(), pf.clone());
            }
            return Ok(Some(pf));
        }
        if depth >= 4 && self.failed.len() < 256 {
            self.failed.insert(target.clone());
        }
        Ok(None)
    }
}
