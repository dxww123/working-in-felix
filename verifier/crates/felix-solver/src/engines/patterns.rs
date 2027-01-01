//! Shared recognition of native and encoded logical connectives.

use felix_core::CanonicalTerm;
pub(super) mod substitution;

/// Candidate tables prioritize outer binders. CoreContext iterates from the
/// innermost binder, so pair types with their indices before reversing order.
pub(super) fn outer_bindings(
    types: &felix_core::CoreContext,
) -> impl Iterator<Item = (usize, &felix_core::CoreType)> {
    types
        .iter()
        .enumerate()
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
}

#[test]
fn mixed_binder_types_are_not_reversed() {
    use felix_core::{CoreContext, CoreType};
    let context = CoreContext::empty()
        .push(CoreType::Set)
        .push(CoreType::Prop);
    let indices = outer_bindings(&context).collect::<Vec<_>>();
    assert_eq!(indices, [(1, &CoreType::Set), (0, &CoreType::Prop)]);
}

/// If an existential has already been opened, its witness body is present
/// in the current context with a rigid ambient binder in the witness slot.
/// Avoid repeating the same elimination in each recursive search stage.
pub(super) fn already_opened<G: Clone + Ord>(
    ctx: &felix_kernel::ProofContext<G>,
    body: &CanonicalTerm<G>,
) -> bool {
    if ctx.types().is_empty() {
        return false;
    }
    ctx.hypotheses().iter().any(|hyp| {
        let mut slots = [None];
        super::prop_inst::match_pattern(body, hyp.term(), 1, 0, &mut slots)
            && matches!(slots[0], None | Some(CanonicalTerm::Bound(_)))
    })
}

/// Detect native `A ∧ B` (`is_classical = false`) or Felix classical conjunction
/// `((A → (B → ⊥)) → ⊥)` (`is_classical = true`, requiring `B != ⊥`).
pub(super) fn extract_conj<G>(
    term: &CanonicalTerm<G>,
) -> Option<(bool, &CanonicalTerm<G>, &CanonicalTerm<G>)> {
    match term {
        CanonicalTerm::And(a, b) => Some((false, a.as_ref(), b.as_ref())),
        CanonicalTerm::Imp(inner, rhs) if matches!(rhs.as_ref(), CanonicalTerm::Falsum) => {
            if let CanonicalTerm::Imp(a, inner_r) = inner.as_ref() {
                if let CanonicalTerm::Imp(b, bot) = inner_r.as_ref() {
                    if matches!(bot.as_ref(), CanonicalTerm::Falsum)
                        && !matches!(b.as_ref(), CanonicalTerm::Falsum)
                    {
                        return Some((true, a.as_ref(), b.as_ref()));
                    }
                }
            }
            None
        }
        _ => None,
    }
}
