//! Rollback for a proof attempt inside one declaration. Auto discharge may
//! append imports and update proof provenance, diagnostics and solver cursors.
//! It cannot register declarations. Keep the entire visible module graph shared.
use super::*;

pub(super) struct ProofCheckpoint {
    imports: usize,
    requests: usize,
    obligations: usize,
    audit: Option<SourceProofAudit>,
    safety: crate::authority::AuthoritySafety,
    escape_authorities: bool,
    header: (
        crate::authority::AuthoritySafety,
        BTreeSet<PreparedRequestId>,
    ),
    origin: Option<String>,
    step_counts: BTreeMap<String, usize>,
    certificates: crate::certificates::ModuleProofs,
    telemetry: felix_solver::SolverTelemetry,
}

impl ModuleDriver {
    pub(super) fn snapshot_speculative_proof_state(&self, imports: usize) -> ProofCheckpoint {
        ProofCheckpoint {
            imports,
            requests: self.emitted_requests.len(),
            obligations: self.recorded_obligations.len(),
            audit: self.current_proof_requests.clone(),
            safety: self.current_proof_safety,
            escape_authorities: self.has_escape_authorities,
            header: self.pending_header_provenance.clone(),
            origin: self.active_auto_origin.clone(),
            step_counts: self.recorded_step_counts.clone(),
            certificates: self.certificates.clone(),
            telemetry: self.internal_solver_telemetry.clone(),
        }
    }

    pub(super) fn restore_speculative_proof_state(
        &mut self,
        auto_imports: &mut ProofImports,
        previous: ProofCheckpoint,
    ) {
        auto_imports.truncate(previous.imports);
        self.emitted_requests.truncate(previous.requests);
        self.recorded_obligations.truncate(previous.obligations);
        self.current_proof_requests = previous.audit;
        self.current_proof_safety = previous.safety;
        self.has_escape_authorities = previous.escape_authorities;
        self.pending_header_provenance = previous.header;
        self.active_auto_origin = previous.origin;
        self.recorded_step_counts = previous.step_counts;
        self.certificates = previous.certificates;
        self.internal_solver_telemetry = previous.telemetry;
        self.escape_authority_cache.borrow_mut().take();
    }
}
