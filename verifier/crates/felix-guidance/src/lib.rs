//! Optional CPU-only loader for the felix-advisor-weights/1 format.
//! The advisor can only propose an ordering and caps for offered solver passes.
#![cfg(feature = "guidance")]

mod features;
mod json;
mod network;
mod policy;
#[cfg(test)]
mod tests;

use std::{
    fs::File,
    io::Read,
    path::Path,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
};

pub use features::PROBE;
use felix_solver::guidance::{
    Advisor, Allocation, Guidance, ModelIdentity, PremiseRequest, Ranking, ScheduleRequest,
    FEATURE_VERSION,
};
use felix_store::ContentHash;
use network::{Network, PremiseScorer};
pub use network::{Estimate, Prediction};
pub use policy::{Mode, Policy};

// Model exports use the whole release fingerprint. Record
// the corresponding solver sources separately so adding CLI code does not
// invalidate training, but changes to the actual engines require review.
const TRAINING_RELEASE: &str = "70ea080b7ad9727c2d7930d265bfc952bdfe0adb4db7211548c53b27167b7e79";
// The earliest v1 bundles identified the same release by a text tag.
// Match that exact legacy identifier by its SHA-256 digest.
const LEGACY_TAG_DIGEST: &str = "2409f5a104334cac55de0c8b87ed856df2107eb2a41e499f155f14243c0ad080";
// Explicit approval for the v1 feature, strategy, and budget contract.
const REVIEWED_SOLVER: &str = "e1b26f3f0b5d54d7744a805c525188c876f35d4a314511c4bb9fe5b842a636ac";
const MAX_BYTES: u64 = 16 * 1024 * 1024;

struct Scheduler {
    network: Network,
    premise_scorer: Option<PremiseScorer>,
    policy: Policy,
    advised: AtomicUsize,
    abstained: AtomicUsize,
}

impl Advisor for Scheduler {
    fn schedule(&self, req: &ScheduleRequest<'_>) -> Option<Vec<Allocation>> {
        let plan = self
            .network
            .predict(req)
            .and_then(|predictions| self.policy.plan(&predictions));
        let counter = if plan.is_some() {
            &self.advised
        } else {
            &self.abstained
        };
        counter.fetch_add(1, Ordering::Relaxed);
        plan
    }

    fn premises(&self, req: &PremiseRequest<'_>) -> Option<Ranking> {
        self.premise_scorer.as_ref()?.rank(req)
    }
}

/// Cheap to clone. All workers and session checks share the same weights.
#[derive(Clone)]
pub struct Model {
    identity: ModelIdentity,
    name: String,
    scheduler: Arc<Scheduler>,
}

impl std::fmt::Debug for Model {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Model")
            .field("name", &self.name)
            .field("mode", &self.mode())
            .finish_non_exhaustive()
    }
}

impl PartialEq for Model {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}
impl Eq for Model {}

impl Model {
    /// Load once, before any verification or cache lookup. No implicit model selection.
    pub fn load(path: &Path, mode: Option<Mode>) -> Result<Self, String> {
        let file = File::open(path).map_err(|e| e.to_string())?;
        if !file.metadata().map_err(|e| e.to_string())?.is_file() {
            return Err("expected a model file".into());
        }
        let mut bytes = Vec::new();
        file.take(MAX_BYTES + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        Self::decode(&bytes, mode)
    }

    fn decode(bytes: &[u8], mode: Option<Mode>) -> Result<Self, String> {
        if bytes.len() as u64 > MAX_BYTES {
            return Err("model exceeds 16 MiB".into());
        }
        let root = json::parse(std::str::from_utf8(bytes).map_err(|_| "expected UTF-8 model")?)?;
        let versions = root.get("versions")?;
        if root.text("format")? != "felix-advisor-weights/1"
            || root.text("portable_format")? != "felix-portable/1"
            || versions.integer("features")? != usize::from(FEATURE_VERSION)
            || FEATURE_VERSION != 1
            || versions.integer("strategies")? != 1
            || versions.integer("deployment")? != 1
        {
            return Err("unsupported model format or schema version".into());
        }
        let version = root.text("solver_version")?;
        if version != TRAINING_RELEASE
            && ContentHash::sha256(version.as_bytes()).to_hex() != LEGACY_TAG_DIGEST
        {
            return Err("incompatible training release".into());
        }
        let digest = env!("FELIX_SOLVER_DIGEST");
        if digest != REVIEWED_SOLVER {
            return Err(format!(
                "unreviewed solver source fingerprint {digest} for v1 guidance"
            ));
        }
        features::validate_schema(&root)?;
        let weights = root.get("weights")?;
        if weights.digest()? != root.text("weights_sha256")? {
            return Err("weights SHA-256 mismatch".into());
        }
        let policy = Policy::load(root.get("policy")?, mode)?;
        let network = Network::load(&root, weights)?;
        let premise_scorer = PremiseScorer::load_optional(weights)?;
        let name = root.text("model_name")?.to_owned();
        let config = format!(
            "felix-advisor/1|{}|{}|{}|cpu-f32|{}",
            env!("FELIX_ADAPTER_DIGEST"),
            env!("FELIX_SOLVER_DIGEST"),
            std::env::consts::ARCH,
            policy.mode
        );
        Ok(Self {
            identity: ModelIdentity {
                model: ContentHash::sha256(bytes).0,
                version: 1,
                configuration: ContentHash::sha256(config.as_bytes()).0,
            },
            name,
            scheduler: Arc::new(Scheduler {
                network,
                premise_scorer,
                policy,
                advised: AtomicUsize::new(0),
                abstained: AtomicUsize::new(0),
            }),
        })
    }

    pub fn guidance(&self) -> Guidance {
        Guidance::new(self.identity, self.scheduler.clone())
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn mode(&self) -> Mode {
        self.scheduler.policy.mode
    }

    /// Cumulative (valid schedules, abstentions). Counters never affect inference.
    pub fn counts(&self) -> (usize, usize) {
        (
            self.scheduler.advised.load(Ordering::Relaxed),
            self.scheduler.abstained.load(Ordering::Relaxed),
        )
    }
}
