//! Deterministic call-by-name conversion machine and checked conversion facade.

pub mod checked;
pub(crate) mod pure;

pub use checked::{
    beta_normalize_checked, convertible_checked, prepare_implication_spine_checked,
    replay_stored_conversion_checked, residualize_head_checked, witness_conversion_checked,
    ConversionCost, ConversionDecision, ConversionFailure, ConversionInputError,
    ConversionInternalError, ConversionLimit, ConversionPool, ConversionRecoveryTyping,
    ConversionReport, ConversionWitnessResult, PreparedSpine, PreparedSpineStep,
    SuccessfulConversion, PRODUCTION_CONVERSION_OPERATION_LIMIT,
};
pub(crate) use checked::{replay_stored_conversion_with_admission_budget, ReplayConversionFailure};
