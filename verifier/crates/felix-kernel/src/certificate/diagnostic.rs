//! Syntax-only snapshots for diagnostic solver runs. Global types come from
//! the specimen, so no authority or proof candidate is returned. Verification
//! never consumes these streams or this typing snapshot.

use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex},
};

use super::{CertificateError::Invalid, Result};
use felix_core::{CoreContext, DecoderLimits, FrozenCheckedCore, GlobalTyping, ScopedCheckedCore};

#[derive(Debug)]
pub struct Input<G> {
    pub context: CoreContext,
    pub goal: ScopedCheckedCore<G>,
    pub hypotheses: Vec<ScopedCheckedCore<G>>,
    pub imports: Vec<FrozenCheckedCore<G>>,
}

pub fn encode<G: Clone + Ord>(
    input: &Input<G>,
    global: impl FnMut(&G) -> Option<Vec<u8>>,
    limits: DecoderLimits,
) -> Result<Vec<u8>> {
    super::encode::encode_input(input, global, limits)
}

/// Construct a self-contained experimental universe from the types of all
/// referenced globals, including evidence preserved across reductions.
pub fn decode<G: Clone + Ord + Send + Sync + 'static>(
    bytes: &[u8],
    mut global: impl FnMut(&[u8]) -> Option<G>,
    limits: DecoderLimits,
) -> Result<(Input<G>, GlobalTyping<G>)> {
    let types = Arc::new(Mutex::new(BTreeMap::new()));
    let lookup = types.clone();
    let visiting = GlobalTyping::from_lookup(move |g: &G| lookup.lock().ok()?.get(g).cloned());
    let input = super::decode::decode_input(
        bytes,
        &visiting,
        |name, ty| {
            let g = global(name)?;
            types
                .lock()
                .ok()?
                .insert(g.clone(), ty.clone())
                .is_none()
                .then_some(g)
        },
        limits,
    )?;
    drop(visiting);
    let frozen = Arc::try_unwrap(types)
        .map_err(|_| Invalid("diagnostic typing"))?
        .into_inner()
        .map_err(|_| Invalid("diagnostic typing"))?;
    Ok((
        input,
        GlobalTyping::from_lookup(move |g| frozen.get(g).cloned()),
    ))
}
