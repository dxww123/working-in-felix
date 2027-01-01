//! The checker and cache key builder share one explicit policy. An advisor
//! can change search decisions only. Proof admission never consults it.
use crate::SolverConfig;
#[cfg(feature = "guidance")]
use {crate::guidance::Guidance, std::sync::Arc};

#[derive(Clone, Debug)]
pub struct VerificationPolicy {
    pub(crate) config: SolverConfig,
    #[cfg(feature = "guidance")]
    pub(crate) guidance: Option<Arc<Guidance>>,
}

impl VerificationPolicy {
    /// Construct the ordinary deterministic policy, even in guidance builds.
    pub fn new(config: SolverConfig) -> Self {
        Self {
            config,
            #[cfg(feature = "guidance")]
            guidance: None,
        }
    }

    pub fn current() -> Self {
        Self::new(SolverConfig::from_env())
    }

    /// Bind one backend and its identity to the entire verification request.
    #[cfg(feature = "guidance")]
    pub fn with_guidance(mut self, guidance: Guidance) -> Self {
        self.guidance = Some(Arc::new(guidance));
        self
    }

    #[cfg(feature = "guidance")]
    pub fn guidance(&self) -> Option<&Guidance> {
        self.guidance.as_deref()
    }

    /// Key bytes for verified modules, disk certificates and snapshots.
    /// Worker count, cache location and external tools do not affect the key.
    pub fn tag(&self) -> Vec<u8> {
        let cfg = self.config;
        // v7 changes formation scope, adjective resolution and proof reconstruction.
        // Trusted modules from v6 may contain claims rejected by the new rules.
        let mut tag = b"felix-kernel-replay-v7\0".to_vec();
        tag.extend(
            [
                cfg.enabled,
                cfg.enable_direct,
                cfg.enable_congruence,
                cfg.enable_prop_inst,
                cfg.enable_superposition,
                cfg.tier2.enabled,
            ]
            .map(u8::from),
        );
        for field in [
            cfg.budget.max_work,
            cfg.budget.max_clauses,
            cfg.budget.max_proof_nodes,
            cfg.tier2.work_multiplier,
            cfg.tier2.clause_multiplier,
            cfg.tier2.proof_node_multiplier,
        ] {
            tag.extend_from_slice(&(field as u64).to_be_bytes());
        }
        tag.push(u8::from(
            std::env::var_os("FELIX_SOLVER_NO_PAR_T2").is_some(),
        ));
        #[cfg(feature = "guidance")]
        if let Some(guidance) = self.guidance() {
            tag.extend(guidance.policy_bytes());
        }
        tag
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_policy_has_v7_cache_bytes() {
        let mut config = SolverConfig::enabled_default();
        config.enable_direct = false;
        config.enable_prop_inst = false;
        config.budget.max_work = 11;
        config.budget.max_clauses = 22;
        config.budget.max_proof_nodes = 33;
        config.tier2.work_multiplier = 44;
        config.tier2.clause_multiplier = 55;
        config.tier2.proof_node_multiplier = 66;
        let mut expected = b"felix-kernel-replay-v7\0\x01\x00\x01\x00\x01\x01".to_vec();
        for field in [11_u64, 22, 33, 44, 55, 66] {
            expected.extend(field.to_be_bytes());
        }
        expected.push(u8::from(
            std::env::var_os("FELIX_SOLVER_NO_PAR_T2").is_some(),
        ));
        assert_eq!(VerificationPolicy::new(config).tag(), expected);
    }

    #[cfg(feature = "guidance")]
    #[test]
    fn guidance_is_explicit_local_and_separate_from_solver_limits() {
        use crate::guidance::{Advisor, ModelIdentity};
        struct Passive;
        impl Advisor for Passive {}
        let identity = ModelIdentity {
            model: [9; 32],
            version: u64::MAX,
            configuration: [7; 32],
        };
        let guidance = Guidance::new(identity, Arc::new(Passive));
        let mut driver = crate::ModuleDriver::new();
        assert!(driver.solver_policy().guidance().is_none());
        let cfg = SolverConfig::enabled_default();
        let plain = VerificationPolicy::new(cfg);
        driver.set_guidance(Some(guidance.clone()));
        driver.set_internal_solver_config(cfg);
        let copy = driver.clone();
        driver.set_guidance(None);
        assert_eq!(driver.solver_policy().tag(), plain.tag());
        assert_eq!(
            copy.solver_policy().guidance().unwrap().identity(),
            identity
        );
        let mut expected = plain.tag();
        expected.extend(guidance.policy_bytes());
        assert_eq!(copy.solver_policy().tag(), expected);
        assert_eq!(plain.with_guidance(guidance).tag(), expected);
    }
}
