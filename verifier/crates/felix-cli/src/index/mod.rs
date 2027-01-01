//! Read-only evidence for diagnostics. Index entries are never proof inputs.
mod build;
mod commands;
mod extract;
mod observed;
mod query;
mod resolve;
mod storage;

use felix_store::ContentHash;
pub(crate) use observed::Observations;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Debug, Default)]
struct Module {
    path: String,
    source: String,
    snapshot: String,
    imports: Vec<String>,
    dependencies: Vec<String>,
    issue: String,
    declarations: Vec<Declaration>,
    usages: Vec<Usage>,
}

#[derive(Debug, Default)]
struct Declaration {
    marker: String,
    kind: String,
    line: usize,
    column: usize,
    through_line: usize,
    through_column: usize,
    statement: String,
    premises: Vec<String>,
    conclusion: String,
    notation: Vec<String>,
    parameters: Vec<String>,
    shape: String,
    omitted: usize,
}

#[derive(Debug)]
struct Usage {
    marker: String,
    owner: String,
    command: String,
    line: usize,
    column: usize,
}

#[derive(Debug)]
struct Observation {
    path: String,
    snapshot: String,
    verifier: String,
    prover: String,
    facts: Vec<Fact>,
}

#[derive(Debug)]
struct Fact {
    marker: String,
    shape: String,
}

#[derive(Debug)]
pub(super) struct Hit {
    pub marker: String,
    pub kind: String,
    pub module: String,
    pub category: String,
    pub status: String,
    pub statement: String,
    pub visibility: String,
    pub basis: String,
    pub id: String,
    pub line: usize,
}

pub(crate) use commands::dispatch;
pub(crate) use query::lookup;
