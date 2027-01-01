//! Recognize permutations from the actual left and right sides of universally
//! quantified equations. An operation may take two curried arguments or one
//! ordered pair. Its remaining parameters must agree at every nested use.
use super::*;

pub(super) struct Operation<'a, G> {
    head: &'a Term<G>,
    paired: bool,
}

impl<'a, G: Eq> Operation<'a, G> {
    pub(super) fn of(term: &'a Term<G>) -> Option<Self> {
        let Term::App(f, arg) = term else { return None };
        if let Term::App(p, _) = arg.as_ref() {
            if matches!(p.as_ref(), Term::App(tag,_) if matches!(tag.as_ref(), Term::Intrinsic(CoreIntrinsicTag::OrderedPair)))
            {
                return Some(Self {
                    head: f,
                    paired: true,
                });
            }
        }
        let Term::App(h, _) = f.as_ref() else {
            return None;
        };
        Some(Self {
            head: h,
            paired: false,
        })
    }

    pub(super) fn split<'t>(&self, term: &'t Term<G>) -> Option<(&'t Term<G>, &'t Term<G>)> {
        let binary = if self.paired {
            let Term::App(h, args) = term else {
                return None;
            };
            if h.as_ref() != self.head {
                return None;
            }
            args.as_ref()
        } else {
            term
        };
        let Term::App(f, y) = binary else { return None };
        let Term::App(h, x) = f.as_ref() else {
            return None;
        };
        let matches = if self.paired {
            matches!(h.as_ref(), Term::Intrinsic(CoreIntrinsicTag::OrderedPair))
        } else {
            h.as_ref() == self.head
        };
        matches.then_some((x, y))
    }

    pub(super) fn app(&self, x: Term<G>, y: Term<G>) -> Term<G>
    where
        G: Clone,
    {
        if self.paired {
            Term::app(
                self.head.clone(),
                Term::app(
                    Term::app(Term::Intrinsic(CoreIntrinsicTag::OrderedPair), x),
                    y,
                ),
            )
        } else {
            Term::app(Term::app(self.head.clone(), x), y)
        }
    }

    fn variables(&self, term: &Term<G>) -> Option<Vec<usize>> {
        let mut stack = vec![term];
        let mut vars = Vec::new();
        while let Some(t) = stack.pop() {
            if let Term::Bound(i) = t {
                vars.push(*i);
            } else {
                let (a, b) = self.split(t)?;
                stack.extend([a, b]);
            }
            if stack.len() + vars.len() > MAX_FACTORS {
                return None;
            }
        }
        vars.sort_unstable();
        Some(vars)
    }
}

pub(super) struct Permutation<'a, G> {
    arity: usize,
    guards: Vec<&'a Term<G>>,
    fixed: Vec<Option<Term<G>>>,
    sides: [&'a Term<G>; 2],
}

impl<'a, G: Clone + Ord> Permutation<'a, G> {
    pub(super) fn from(
        mut term: &'a Term<G>,
        op: &Operation<'_, G>,
        ctx: &ProofContext<G>,
        budget: &mut BudgetTracker,
    ) -> Option<Self> {
        let mut arity = 0;
        while let Term::Forall(CoreType::Set, body) = term {
            arity += 1;
            term = body;
        }
        if !(2..=MAX_FACTORS).contains(&arity) {
            return None;
        }
        let mut guards = Vec::new();
        while let Term::Imp(guard, body) = term {
            if guards.len() == MAX_FACTORS {
                return None;
            }
            guards.push(guard.as_ref());
            term = body;
        }
        let Term::Eq(CoreType::Set, l, r) = term else {
            return None;
        };
        let shape = Operation::of(l)?;
        if shape.paired != op.paired || shape.variables(l)? != shape.variables(r)? || l == r {
            return None;
        }
        let mut slots = vec![None; arity];
        if !match_pattern(shape.head, op.head, arity, 0, &mut slots) {
            return None;
        }
        // Parameters absent from the operation may be fixed by a guard.
        // Match these once per rule, never once per term in the frontier.
        let operands = shape.variables(l)?;
        for guard in &guards {
            if !matches!(guard, Term::Eq(CoreType::Set, ..)) {
                continue;
            }
            let vars = felix_core::canonical_free_indices_with(
                &mut || budget.consume_work(1).then_some(()).ok_or(()),
                guard,
            )
            .ok()?;
            if vars.iter().any(|v| operands.contains(v))
                || vars.iter().all(|v| slots[arity - 1 - v].is_some())
            {
                continue;
            }
            for h in ctx.hypotheses() {
                if !matches!(h.term(), Term::Eq(CoreType::Set, ..)) {
                    continue;
                }
                if !budget.consume_work(1) {
                    return None;
                }
                let mut next = slots.clone();
                if match_pattern(guard, h.term(), arity, 0, &mut next) {
                    slots = next;
                    break;
                }
            }
        }
        Some(Self {
            fixed: slots,
            arity,
            guards,
            sides: [l, r],
        })
    }

    pub(super) fn alternatives(
        &self,
        t: &Term<G>,
        facts: &BTreeSet<&Term<G>>,
        out: &mut Vec<Term<G>>,
        allow_derived: bool,
    ) {
        for i in 0..2 {
            let mut slots = self.fixed.clone();
            if !match_pattern(self.sides[i], t, self.arity, 0, &mut slots) {
                continue;
            }
            let Some(args) = slots.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            if allow_derived
                || self
                    .guards
                    .iter()
                    .all(|g| facts.contains(&instantiate_many(g, &args)))
            {
                out.push(instantiate_many(self.sides[1 - i], &args));
            }
        }
    }
}
