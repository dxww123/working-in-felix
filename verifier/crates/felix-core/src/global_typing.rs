//! Immutable owner-created views of global types (`Felix.Checking.GlobalTyping`).

use std::convert::Infallible;
use std::fmt;
use std::sync::Arc;

use crate::types::CoreType;

type GlobalLookupFn<G> = dyn Fn(&G) -> Option<CoreType> + Send + Sync;

/// Immutable global typing snapshot. Public callers may only perform point
/// lookups or construct the empty-universe snapshot (`empty_global_typing`).
/// Inhabited snapshots are constructed via `from_lookup` only by trusted
/// universe owners.
#[derive(Clone)]
pub struct GlobalTyping<G> {
    lookup: Arc<GlobalLookupFn<G>>,
}

impl<G> fmt::Debug for GlobalTyping<G> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GlobalTyping(<snapshot>)")
    }
}

impl<G> GlobalTyping<G> {
    /// Construct a global typing snapshot from a lookup closure.
    /// In production, only validated object-closure owners construct inhabited snapshots.
    pub fn from_lookup<F>(lookup: F) -> Self
    where
        F: Fn(&G) -> Option<CoreType> + Send + Sync + 'static,
    {
        Self {
            lookup: Arc::new(lookup),
        }
    }

    #[inline]
    pub fn lookup(&self, global: &G) -> Option<CoreType> {
        (self.lookup)(global)
    }
}

/// The unique global typing snapshot for a universe with no inhabitants.
pub fn empty_global_typing() -> GlobalTyping<Infallible> {
    GlobalTyping::from_lookup(|never: &Infallible| match *never {})
}
