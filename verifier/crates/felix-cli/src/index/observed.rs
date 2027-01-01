//! Optional post-verification evidence. This data is informational only.
//! Nothing is persisted until the whole graph has passed with clean authority.
use super::*;
use crate::module_pipeline::ModuleSource;
use felix_checking::{declaration::ModuleArtifact, GlobalId};
use felix_core::{CanonicalTerm as Term, CoreType, FrozenCheckedCore};
use std::sync::{Mutex, OnceLock};

#[derive(Debug)]
pub(crate) struct Observations {
    root: Option<PathBuf>,
    by_owner: Mutex<HashMap<usize, Vec<Fact>>>,
}

fn head(term: &Term<GlobalId>) -> String {
    use Term::*;
    let mut t = term;
    let mut args = 0;
    while let App(func, _) = t {
        if args >= 32 {
            return "application(…)".to_string();
        }
        t = func;
        args += 1;
    }
    let tag = match t {
        Intrinsic(tag) => format!("{tag:?}"),
        Global(_) => "global".to_owned(),
        Bound(index) => format!("bound({index})"),
        LogicalSelect(_) => "choice".into(),
        OpaqueInteger(_) => "integer".into(),
        App(..) => "application".into(),
        Lam(..) => "lambda".into(),
        Falsum => "false".into(),
        Truth => "true".into(),
        Not(_) => "not".into(),
        And(..) => "and".into(),
        Or(..) => "or".into(),
        Imp(..) => "implies".into(),
        Eq(..) => "equality".into(),
        Forall(..) => "forall".into(),
        Exists(..) => "exists".into(),
    };
    if args == 0 {
        tag
    } else {
        format!("{tag}/{args}")
    }
}

// Never serialize owner-relative GlobalId numbers across graph snapshots.
fn fact(marker: &str, checked: &FrozenCheckedCore<GlobalId>) -> Fact {
    let mut term = checked.term();
    let mut components = Vec::new();
    for _ in 0..32 {
        match term {
            Term::Forall(ty, body) => {
                components.push(format!(
                    "∀ {}",
                    match ty {
                        CoreType::Prop => "prop",
                        CoreType::Set => "set",
                        CoreType::Arrow(..) => "function",
                    }
                ));
                term = body;
            }
            Term::Imp(antecedent, body) => {
                components.push(head(antecedent));
                term = body;
            }
            _ => break,
        }
    }
    components.push(head(term));
    Fact {
        marker: marker.to_owned(),
        shape: components.join(" → "),
    }
}

pub(super) fn verifier() -> Option<&'static str> {
    static IDENT: OnceLock<Option<String>> = OnceLock::new();
    IDENT
        .get_or_init(|| {
            let bytes = crate::current_binary_fingerprint();
            Some(ContentHash(bytes.try_into().ok()?).to_hex())
        })
        .as_deref()
}

impl Observations {
    pub(crate) fn new(sources: &[ModuleSource]) -> Self {
        Self {
            root: sources
                .last()
                .and_then(|source| storage::library_of(&source.path))
                .filter(|root| storage::exists(root)),
            by_owner: Mutex::default(),
        }
    }
    pub(crate) fn collect(&self, owner: usize, artifact: &ModuleArtifact) {
        if self.root.is_none() {
            return;
        }
        let facts = artifact
            .local_facts()
            .map(|(name, term)| fact(name, term))
            .collect();
        if let Ok(mut table) = self.by_owner.lock() {
            table.insert(owner, facts);
        }
    }
    pub(crate) fn save(&self, sources: &[ModuleSource], prover_id: &[u8]) {
        let Some(root) = &self.root else { return };
        if prover_id.is_empty() || !storage::exists(root) {
            return;
        }
        let Some(verifier) = verifier() else {
            return;
        };
        let Ok(mut observations) = self.by_owner.lock() else {
            return;
        };
        let prover = storage::hash(prover_id);
        let mut old = storage::read::<Vec<Observation>>(root, storage::HISTORY)
            .unwrap_or_default()
            .into_iter()
            .map(|o| (o.path.clone(), o))
            .collect::<BTreeMap<_, _>>();
        let mut keys = Vec::<String>::new();
        let mut changed = false;
        for (owner, source) in sources.iter().enumerate() {
            let Ok(absolute) = std::path::absolute(&source.path) else {
                return;
            };
            let matching_name = |path: &Path| {
                storage::relative(root, path).filter(|name| {
                    ContentHash::sha256(root.join(name).as_os_str().as_encoded_bytes())
                        == source.path_hash
                })
            };
            let Some(path) = matching_name(&absolute)
                .or_else(|| matching_name(&source.path.canonicalize().ok()?))
            else {
                return;
            };
            if source.direct_imports.iter().any(|&d| d >= owner) {
                return;
            }
            let snapshot = storage::snapshot(
                &path,
                &source.source_hash.to_hex(),
                source.prelude,
                source.direct_imports.iter().map(|&d| &keys[d]),
            );
            keys.push(snapshot.clone());
            let new = observations.remove(&owner);
            if old.get(&path).is_some_and(|entry| {
                entry.snapshot == snapshot
                    && entry.verifier == verifier
                    && entry.prover == prover
                    && (new.is_none() || !entry.facts.is_empty())
            }) {
                continue;
            }
            changed = true;
            old.insert(
                path.clone(),
                Observation {
                    path,
                    snapshot,
                    verifier: verifier.to_owned(),
                    prover: prover.clone(),
                    facts: new.unwrap_or_default(),
                },
            );
        }
        if changed {
            // Concurrent recorders may lose optional hints. They cannot change
            // a verification outcome or expose a partial generation.
            let _ = storage::write(
                root,
                storage::HISTORY,
                &old.into_values().collect::<Vec<_>>(),
            );
        }
    }
}
