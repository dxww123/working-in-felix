//! Read-only snapshots of unsuccessful backward-chain branches, collected
//! before the prover unwinds. These are explanations of particular attempts;
//! no attempt proves that its premise is necessary or unprovable.
use super::match_term::{CompiledRule, EliminationStep};
use crate::GlobalId;
use felix_core::{CanonicalTerm, CoreType, ScopedCheckedCore};
use felix_kernel::{BuiltProof, ImportIx};

const SAMPLES: usize = 8;
const SLOTS: usize = 8;
type Term = CanonicalTerm<GlobalId>;
type Goal = ScopedCheckedCore<GlobalId>;

pub(crate) enum Cause {
    Unproved { index: usize, premise: Term },
    Unresolved { slot: usize, expected: CoreType },
}

pub(crate) struct Attempt {
    pub depth: usize,
    pub source: BuiltProof<GlobalId>,
    pub direction: &'static str,
    pub goal: Goal,
    pub substitution: Vec<Option<Term>>,
    pub cause: Cause,
}

#[derive(Default)]
pub(crate) struct RuleTrace {
    /// Original citation or derived-view ordinal before deduplication, keyed
    /// by its *actual import ID*. Source indices in search are unrelated.
    pub imports: Vec<(ImportIx, usize)>,
    pub attempts: Vec<Attempt>,
    pub truncated: bool,
}

fn direction(steps: &[EliminationStep], sym: bool) -> &'static str {
    if sym {
        return "symmetric";
    }
    for step in steps.iter().take(128) {
        if let EliminationStep::IffApply { forward, .. } = step {
            return if *forward { "forward" } else { "reverse" };
        }
    }
    "specialization"
}

impl RuleTrace {
    pub(crate) fn bind(&mut self, id: ImportIx, position: usize) {
        if self.imports.len() < 128 {
            self.imports.push((id, position));
        } else {
            self.truncated = true;
        }
    }

    fn observe(&mut self, depth: usize, arity: usize, make: impl FnOnce() -> Attempt) {
        // Reserve space for outer failed applications even when recursive
        // premise discharge has already encountered many deeper misses.
        if self.attempts.len() == SAMPLES {
            self.truncated = true;
            if self.attempts[SAMPLES - 1].depth <= depth {
                return;
            }
            self.attempts.pop();
        }
        self.truncated |= arity > SLOTS;
        let idx = self.attempts.partition_point(|a| a.depth <= depth);
        self.attempts.insert(idx, make());
    }

    pub(super) fn direct(
        &mut self,
        depth: usize,
        source: &BuiltProof<GlobalId>,
        goal: &Goal,
        premise: &Goal,
        direction: &'static str,
    ) {
        self.observe(depth, 0, || Attempt {
            depth,
            source: source.clone(),
            goal: goal.clone(),
            direction,
            substitution: Vec::new(),
            cause: Cause::Unproved {
                index: 0,
                premise: premise.term().clone(),
            },
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn unproved(
        &mut self,
        depth: usize,
        source: &BuiltProof<GlobalId>,
        goal: &Goal,
        steps: &[EliminationStep],
        subst: &[Term],
        sym: bool,
        index: usize,
        premise: &Goal,
    ) {
        self.observe(depth, subst.len(), || Attempt {
            depth,
            source: source.clone(),
            goal: goal.clone(),
            direction: direction(steps, sym),
            substitution: subst.iter().take(SLOTS).cloned().map(Some).collect(),
            cause: Cause::Unproved {
                index,
                premise: premise.term().clone(),
            },
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn undetermined(
        &mut self,
        depth: usize,
        source: &BuiltProof<GlobalId>,
        goal: &Goal,
        rule: &CompiledRule,
        subst: &[Option<Term>],
        slot: usize,
        sym: bool,
    ) {
        let Some(expected) = rule.binder_types.get(slot) else {
            return;
        };
        self.observe(depth, subst.len(), || Attempt {
            depth,
            source: source.clone(),
            goal: goal.clone(),
            direction: direction(&rule.eliminations, sym),
            substitution: subst.iter().take(SLOTS).cloned().collect(),
            cause: Cause::Unresolved {
                slot,
                expected: expected.clone(),
            },
        });
    }
}
