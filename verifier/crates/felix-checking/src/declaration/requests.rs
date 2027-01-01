//! Pending ATP work belongs to the current module. All rollback paths truncate
//! through this buffer so speculative proof attempts do not leak capacity.
use super::{CheckingError, PreparedVerificationRequest, ProofDiagnostic};
use std::sync::Arc;

// Independent of the semantic queue budget; crossing it may only trim diagnostics.
const DIAGNOSTIC_BYTES: usize = 8 << 20;

#[derive(Clone, Copy, Debug)]
pub struct AtpLimits {
    pub requests: usize,
    pub bytes: usize,
}

impl Default for AtpLimits {
    fn default() -> Self {
        Self {
            requests: 16_384,
            bytes: 128 << 20,
        }
    }
}

/// Optional process-wide accounting provided by the caller. Each driver and
/// its transactional snapshots use the same module account. Reserve before
/// serialization, when there is no pending text on the stack to block on.
pub trait AtpBudget: std::fmt::Debug + Send + Sync {
    fn reserve(self: Arc<Self>, bound: usize) -> Box<dyn AtpReservation>;
}

/// Dropping an uncommitted reservation must release its entire allowance.
/// Once retained, release only the actual bytes when the last owner drops.
pub trait AtpReservation: std::fmt::Debug + Send + Sync {
    fn retain(&mut self, bytes: usize) -> Result<(), CheckingError>;
}

/// Immutable diagnostic request. Dereferences to the original transport
/// type for inspection or export. Snapshot clones and drains share the same
/// text and charge until the final owner (including a dump consumer) exits.
#[derive(Clone, Debug)]
pub struct EmittedRequest(Arc<Retained>);

#[derive(Debug)]
struct Retained {
    request: PreparedVerificationRequest,
    // Fields drop in declaration order, so the payload dies before the lease.
    _lease: Option<Box<dyn AtpReservation>>,
}

impl std::ops::Deref for EmittedRequest {
    type Target = PreparedVerificationRequest;
    fn deref(&self) -> &Self::Target {
        &self.0.request
    }
}

pub(super) struct Slot(Option<Box<dyn AtpReservation>>);
type Entry = (String, EmittedRequest);
#[derive(Debug, Default)]
pub(super) struct RequestBuffer {
    entries: Vec<Entry>,
    // Draining transfers diagnostics, never proof authority. A speculative
    // rollback can drop queued entries, but cannot retract an earlier drain.
    drained_pending: bool,
    origins: Vec<Option<ProofDiagnostic>>,
    origin_bytes: usize,
    limits: AtpLimits,
    bytes: usize,
    budget: Option<Arc<dyn AtpBudget>>,
}

impl Clone for RequestBuffer {
    fn clone(&self) -> Self {
        // Vec/String clones need not preserve the original allocation capacity.
        let origins = self.origins.clone();
        let origin_bytes = origins
            .iter()
            .flatten()
            .map(ProofDiagnostic::heap_bytes)
            .sum();
        Self {
            entries: self.entries.clone(),
            drained_pending: self.drained_pending,
            origins,
            origin_bytes,
            limits: self.limits,
            bytes: self.bytes,
            budget: self.budget.clone(),
        }
    }
}

fn admit(
    resource: &'static str,
    used: usize,
    amount: usize,
    limit: usize,
) -> Result<usize, CheckingError> {
    match used.checked_add(amount) {
        Some(total) if total <= limit => Ok(total),
        total => Err(CheckingError::AtpLimitExceeded {
            resource,
            requested: total.unwrap_or(usize::MAX),
            limit,
        }),
    }
}

impl RequestBuffer {
    pub(super) fn len(&self) -> usize {
        self.entries.len()
    }
    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    pub(super) fn has_pending(&self) -> bool {
        self.drained_pending || !self.is_empty()
    }
    pub(super) fn as_slice(&self) -> &[Entry] {
        &self.entries
    }
    pub(super) fn origins(&self) -> &[Option<ProofDiagnostic>] {
        &self.origins
    }
    pub(super) fn can_record_origin(&self) -> bool {
        self.origin_bytes.saturating_add(4096) <= DIAGNOSTIC_BYTES
    }
    pub(super) fn annotate_last(&mut self, mut origin: ProofDiagnostic) {
        let Some(slot @ None) = self.origins.last_mut() else {
            return;
        };
        if self.origin_bytes.saturating_add(origin.heap_bytes()) > DIAGNOSTIC_BYTES {
            // Retain the exact position and subgoal even when no room for context is left.
            origin = ProofDiagnostic {
                location: origin.location,
                subgoal: origin.subgoal,
                solver: origin.solver,
                truncated: true,
                ..Default::default()
            };
        }
        self.origin_bytes += origin.heap_bytes();
        *slot = Some(origin);
    }
    pub(super) fn set_limits(&mut self, limits: AtpLimits) -> Result<(), CheckingError> {
        admit("module ATP requests", self.len(), 0, limits.requests)?;
        admit("module ATP bytes", self.bytes, 0, limits.bytes)?;
        self.limits = limits;
        Ok(())
    }

    pub(super) fn set_budget(&mut self, budget: Arc<dyn AtpBudget>) {
        assert!(
            self.entries.is_empty(),
            "install ATP budget before checking"
        );
        self.budget = Some(budget);
    }

    pub(super) fn begin(&self, max_bytes: usize) -> Result<Slot, CheckingError> {
        admit("module ATP requests", self.len(), 1, self.limits.requests)?;
        let bound = (self.limits.bytes - self.bytes).min(max_bytes);
        Ok(Slot(self.budget.as_ref().map(|b| b.clone().reserve(bound))))
    }

    pub(super) fn commit(
        &mut self,
        mut slot: Slot,
        marker: &str,
        request: PreparedVerificationRequest,
    ) -> Result<(), CheckingError> {
        let bytes = request.problem_bytes();
        let used = admit("module ATP bytes", self.bytes, bytes, self.limits.bytes)?;
        if let Some(lease) = &mut slot.0 {
            lease.retain(bytes)?;
        }
        let request = EmittedRequest(Arc::new(Retained {
            request,
            _lease: slot.0,
        }));
        self.entries.push((marker.to_owned(), request));
        self.origins.push(None);
        self.bytes = used;
        Ok(())
    }

    #[cfg(test)]
    fn push(
        &mut self,
        marker: &str,
        request: PreparedVerificationRequest,
    ) -> Result<(), CheckingError> {
        self.commit(self.begin(request.problem_bytes())?, marker, request)
    }

    pub(super) fn truncate(&mut self, len: usize) {
        if len < self.len() {
            for origin in self.origins.drain(len..).flatten() {
                self.origin_bytes -= origin.heap_bytes();
            }
            for (_, request) in self.entries.drain(len..) {
                self.bytes -= request.problem_bytes();
            }
        }
    }

    pub(super) fn take(&mut self) -> Vec<Entry> {
        self.take_with_origins().0
    }
    pub(super) fn take_with_origins(&mut self) -> (Vec<Entry>, Vec<Option<ProofDiagnostic>>) {
        self.drained_pending |= !self.is_empty();
        self.origin_bytes = 0;
        self.bytes = 0;
        (
            std::mem::take(&mut self.entries),
            std::mem::take(&mut self.origins),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use felix_provers::{VampireTaskMode, VerificationDialect};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    #[derive(Debug, Default)]
    struct Meter {
        live: AtomicUsize,
    }

    #[derive(Debug)]
    struct Credit(Arc<Meter>, usize);

    impl AtpBudget for Meter {
        fn reserve(self: Arc<Self>, bound: usize) -> Box<dyn AtpReservation> {
            self.live.fetch_add(bound, Relaxed);
            Box::new(Credit(self, bound))
        }
    }

    impl AtpReservation for Credit {
        fn retain(&mut self, bytes: usize) -> Result<(), CheckingError> {
            self.0.live.fetch_sub(self.1 - bytes, Relaxed);
            self.1 = bytes;
            Ok(())
        }
    }
    impl Drop for Credit {
        fn drop(&mut self) {
            self.0.live.fetch_sub(self.1, Relaxed);
        }
    }
    fn req(bytes: usize, next: Option<PreparedVerificationRequest>) -> PreparedVerificationRequest {
        PreparedVerificationRequest {
            dialect: VerificationDialect::Fof,
            mode: VampireTaskMode::Theorem,
            problem_text: "x".repeat(bytes),
            fallback: next.map(Into::into),
        }
    }

    #[test]
    fn snapshot_rollback_and_drain_release_only_the_last_reference() {
        let meter = Arc::new(Meter::default());
        let used = || meter.live.load(Relaxed);
        let mut q = RequestBuffer::default();
        q.set_limits(AtpLimits {
            requests: 2,
            bytes: 20,
        })
        .unwrap();
        q.set_budget(meter.clone());
        assert_eq!(used(), 0);
        let slot = q.begin(40).unwrap();
        assert_eq!(used(), 20);
        drop(slot);
        assert_eq!(used(), 0);
        let slot = q.begin(16).unwrap();
        assert_eq!(used(), 16);
        q.commit(slot, "one", req(3, Some(req(4, None)))).unwrap();
        let mut snapshot = q.clone();
        assert_eq!(used(), 7);
        assert!(std::ptr::eq(&*q.entries[0].1, &*snapshot.entries[0].1));
        q.push("two", req(6, None)).unwrap();
        assert_eq!(used(), 13);
        assert!(q.begin(1).is_err());
        q.truncate(0);
        assert_eq!(used(), 7);
        assert!(snapshot.push("oversized", req(14, None)).is_err());
        assert_eq!(used(), 7);
        let batch = snapshot.take();
        drop((q, snapshot));
        assert_eq!(used(), 7);
        drop(batch);
        assert_eq!(used(), 0);
    }

    #[test]
    fn origin_budget_never_drops_a_request_and_rolls_back_with_the_queue() {
        let mut q = RequestBuffer::default();
        let mk = |n| ProofDiagnostic {
            declaration: "label".into(),
            goal: Some("x".repeat(n)),
            subgoal: 1,
            ..Default::default()
        };
        q.push("label", req(1, None)).unwrap();
        q.annotate_last(mk(12));
        let before = q.origin_bytes;
        q.push("label", req(2, None)).unwrap();
        q.annotate_last(mk(DIAGNOSTIC_BYTES));
        assert_eq!(q.len(), 2);
        assert_eq!(q.origins().len(), 2);
        assert!(q.origins()[1].as_ref().unwrap().truncated);
        assert!(q.origin_bytes <= DIAGNOSTIC_BYTES);
        q.truncate(1);
        assert_eq!(q.origin_bytes, before);
        assert_eq!(q.take().len(), 1);
        assert_eq!(q.origin_bytes, 0);
        assert!(q.origins().is_empty());
    }

    #[test]
    fn atp_limits_count_every_tier_and_restore_capacity() {
        let mut q = RequestBuffer::default();
        q.set_limits(AtpLimits {
            requests: 2,
            bytes: 8,
        })
        .unwrap();
        q.push("a", req(3, None)).unwrap();
        assert!(matches!(
            q.push("b", req(2, Some(req(2, Some(req(2, None)))))),
            Err(CheckingError::AtpLimitExceeded {
                requested: 9,
                limit: 8,
                ..
            })
        ));
        assert_eq!((q.len(), q.bytes), (1, 3));
        q.push("b", req(2, Some(req(3, None)))).unwrap();
        assert!(matches!(
            q.push("c", req(0, None)),
            Err(CheckingError::AtpLimitExceeded {
                requested: 3,
                limit: 2,
                ..
            })
        ));
        q.truncate(1);
        q.push("b", req(5, None)).unwrap();
        assert_eq!(q.take().len(), 2);
        assert!(q.push("c", req(9, None)).is_err());
        q.push("c", req(8, None)).unwrap();
        assert!(admit("bytes", usize::MAX, 1, usize::MAX).is_err());
    }
}
