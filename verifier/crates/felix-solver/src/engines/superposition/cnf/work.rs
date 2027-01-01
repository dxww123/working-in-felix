//! One prepaid block covers up to 32 elementary CNF operations (one bounded
//! distribution block). Keep its unused tail across formulas, polarities,
//! retries and definitions. Unlike an inference, a visit usually only tests
//! a constructor or adds a small pair of counters.
use crate::engines::BudgetTracker;
use crate::IncompleteReason;

pub(super) struct Work<'a> {
    budget: &'a mut BudgetTracker,
    credit: usize,
    failure: Option<IncompleteReason>,
    #[cfg(test)]
    pub(super) signed_visits: usize,
}

impl<'a> Work<'a> {
    pub(super) fn new(budget: &'a mut BudgetTracker) -> Self {
        Self {
            budget,
            credit: 0,
            failure: None,
            #[cfg(test)]
            signed_visits: 0,
        }
    }

    // Unsupported formulas allow a fallback. Resource failures are sticky and
    // abort the entire pass, including any clauses produced before the failure.
    pub(super) fn check(&self) -> Result<(), IncompleteReason> {
        self.failure.map_or(Ok(()), Err)
    }

    pub(super) fn charge(&mut self, operations: usize) -> Option<()> {
        self.check().ok()?;
        if !self.budget.prepay(operations, &mut self.credit) {
            self.failure = Some(IncompleteReason::BudgetExhausted);
            return None;
        }
        Some(())
    }

    pub(super) fn visit(&mut self) -> Option<()> {
        self.charge(1)?;
        #[cfg(test)]
        {
            self.signed_visits += 1;
            super::tests::PORTFOLIO_VISITS.with(|n| n.set(n.get() + 1));
        }
        Some(())
    }

    pub(super) fn clauses(&mut self, count: usize) -> Option<()> {
        self.append(0, count)
    }

    // Check aggregate retention before appending, but bill only new rows.
    pub(super) fn append(&mut self, previous: usize, count: usize) -> Option<()> {
        self.check().ok()?;
        if previous
            .checked_add(count)
            .is_none_or(|n| n > self.budget.max_clauses())
        {
            self.failure = Some(IncompleteReason::ClauseLimit);
            return None;
        }
        self.charge(count)
    }

    pub(super) fn spend(&mut self, count: usize) -> Result<(), IncompleteReason> {
        self.charge(count);
        self.check()
    }

    pub(super) fn retain(&mut self, previous: usize, count: usize) -> Result<(), IncompleteReason> {
        self.append(previous, count);
        self.check()
    }
}
