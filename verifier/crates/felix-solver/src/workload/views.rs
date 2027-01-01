//! Link each scheduler view (including projections) back to the ordered
//! experiment input. Only identity is used, never formula equality.
use crate::SolverProblem;
use std::{cell::RefCell, collections::BTreeMap, marker::PhantomData, rc::Rc};

type Index = BTreeMap<usize, usize>;

thread_local! {
    static SLOTS: RefCell<Option<Index>> = const { RefCell::new(None) };
}

pub(super) struct Scope(Option<Index>, PhantomData<Rc<()>>);

impl Drop for Scope {
    fn drop(&mut self) {
        SLOTS.set(self.0.take());
    }
}

pub(super) fn enter<G>(problem: &SolverProblem<'_, G>) -> Scope {
    let mut slots = Index::new();
    for (index, premise) in problem.premises.iter().enumerate() {
        let key = std::ptr::from_ref(premise.fact) as usize;
        if slots.insert(key, index).is_some() {
            // A caller outside NativeProbe can alias premises. Never
            // manufacture provenance when the mapping would be ambiguous.
            return Scope(SLOTS.replace(None), PhantomData);
        }
    }
    Scope(SLOTS.replace(Some(slots)), PhantomData)
}

pub(crate) fn resolve<G>(problem: &SolverProblem<'_, G>) -> Option<Vec<usize>> {
    SLOTS.with_borrow(|slots| {
        let index = slots.as_ref()?;
        problem
            .premises
            .iter()
            .map(|p| index.get(&(std::ptr::from_ref(p.fact) as usize)).copied())
            .collect()
    })
}
