//! Module IDs can be reused across independent checks. Pin each imported slot
//! to a live version without retaining ancestor states.

use super::*;

// The allocation itself is the identity. Keeping a reference prevents address
// reuse while a dependent artifact exists, even after its parent was dropped.
type Version = Arc<()>;

#[derive(Clone, Debug, Default)]
pub(super) struct Publication {
    version: Version,
    parents: Arc<[(u32, Version)]>,
}

impl Publication {
    /// Match the live dependency versions without copying an entire driver or
    /// rebuilding ordered import maps for each module read from disk. The
    /// supplied map contains exactly one artifact per visible module.
    pub(super) fn from_verified_imports(
        imports: &std::collections::HashMap<u32, ModuleArtifact>,
    ) -> Option<Self> {
        let mut ancestors = ModuleMask::default();
        for module in imports.values() {
            for (parent, expected) in module.state.publication.parents.iter() {
                let actual = &imports.get(parent)?.state.publication.version;
                if !Arc::ptr_eq(actual, expected) {
                    return None;
                }
                ancestors.insert(*parent);
            }
        }
        let parents = imports
            .iter()
            .filter(|(owner, _)| !ancestors.contains(**owner))
            .map(|(&owner, m)| (owner, Arc::clone(&m.state.publication.version)))
            .collect();
        Some(Self {
            version: Arc::new(()),
            parents,
        })
    }

    pub(super) fn matches_dependencies<'a>(
        &self,
        get: impl Fn(u32) -> Option<&'a ModuleArtifact>,
    ) -> bool {
        self.parents.iter().all(|(parent, expected)| {
            get(*parent).is_some_and(|m| Arc::ptr_eq(&m.state.publication.version, expected))
        })
    }
}

#[derive(Clone, Debug, Default)]
struct Imports {
    versions: BTreeMap<u32, Publication>,
    // Only maximal imports need a new edge: every other version is already
    // required by one of them. In a chain each publication has one parent.
    roots: BTreeSet<u32>,
}

#[derive(Clone, Debug, Default)]
pub(in crate::declaration) struct ModuleOrigins {
    imports: Arc<Imports>,
    writing: Option<(u32, Publication)>,
}

impl Imports {
    fn include(&mut self, owner: u32, publication: Publication) {
        for (id, _) in publication.parents.iter() {
            self.roots.remove(id);
        }
        self.roots.insert(owner);
        self.versions.insert(owner, publication);
    }

    /// Visibility can change between batches for a single owner. Keep the
    /// union of the versions available at each write, reduced to its maximal
    /// elements. Normal workers see all roots and need no graph traversal.
    fn parents(
        &self,
        visible: Option<&ModuleMask>,
        prior: Option<&Publication>,
    ) -> Arc<[(u32, Version)]> {
        let select = |id| is_owner_visible(visible, id);
        let narrow;
        let roots = if self.roots.iter().all(|&id| select(id)) {
            &self.roots
        } else {
            let mut selected: BTreeSet<_> = self
                .versions
                .keys()
                .copied()
                .filter(|&id| select(id))
                .collect();
            if let Some(previous) = prior {
                selected.extend(previous.parents.iter().map(|p| p.0));
            }
            let mut stack: Vec<_> = selected.iter().copied().collect();
            let mut visited = BTreeSet::new();
            while let Some(id) = stack.pop() {
                if visited.insert(id) {
                    for &(parent, _) in self.versions[&id].parents.iter() {
                        selected.remove(&parent);
                        stack.push(parent);
                    }
                }
            }
            narrow = selected;
            &narrow
        };
        roots
            .iter()
            .map(|&id| (id, self.versions[&id].version.clone()))
            .collect()
    }
}

impl ModuleOrigins {
    /// The seed, if any, is already closed. Check just the new edges, in any
    /// input order, before exposing the merged state to a worker.
    pub(super) fn admit(
        &mut self,
        artifacts: &BTreeMap<u32, &ModuleArtifact>,
    ) -> Result<(), CheckingError> {
        if artifacts.is_empty() {
            return Ok(());
        }
        let imports = Arc::make_mut(&mut self.imports);
        for (&owner, artifact) in artifacts {
            let version = &artifact.state.publication;
            if imports.versions.insert(owner, version.clone()).is_some() {
                return Err(artifact_error("duplicate imported module identity"));
            }
            imports.roots.insert(owner);
        }
        for (&owner, artifact) in artifacts {
            for (parent, expected) in artifact.state.publication.parents.iter() {
                let Some(actual) = imports.versions.get(parent) else {
                    return Err(artifact_error(format!(
                        "module {owner} requires missing import {parent}"
                    )));
                };
                if !Arc::ptr_eq(expected, &actual.version) {
                    return Err(artifact_error(format!(
                        "module {owner} was checked against a different version of import {parent}"
                    )));
                }
                imports.roots.remove(parent);
            }
        }
        Ok(())
    }

    // A driver may check several owners in sequence. Retain the version that
    // an unchanged clone of the preceding owner would export. Read-only scope
    // switches do not create new versions or let imported owners be rewritten.
    fn prepare_owner(&mut self, owner: u32) -> Result<(), CheckingError> {
        if owner >= 1 << 31 || self.imports.versions.contains_key(&owner) {
            return Err(artifact_error(format!(
                "cannot write or publish imported or reserved module {owner}"
            )));
        }
        if let Some((previous, version)) = self.writing.take_if(|(id, _)| *id != owner) {
            Arc::make_mut(&mut self.imports).include(previous, version);
        }
        Ok(())
    }

    pub(in crate::declaration) fn begin_write(
        &mut self,
        owner: u32,
        visible: Option<&ModuleMask>,
    ) -> Result<(), CheckingError> {
        self.prepare_owner(owner)?;
        let prior = self.writing.as_ref().map(|(_, p)| p);
        let parents = self.imports.parents(visible, prior);
        self.writing = Some((
            owner,
            Publication {
                version: Arc::new(()),
                parents,
            },
        ));
        Ok(())
    }

    pub(super) fn publication(&mut self, owner: u32) -> Result<Publication, CheckingError> {
        self.prepare_owner(owner)?;
        // A never-written export is independent, even in a cumulative seed.
        Ok(self.writing.take().map(|(_, p)| p).unwrap_or_default())
    }

    pub(super) fn include_publication(&mut self, owner: u32, publication: &Publication) {
        Arc::make_mut(&mut self.imports).include(owner, publication.clone());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration::tests::check_snippet;
    use felix_syntax::Lexicon;

    fn mask(owners: &[u32]) -> Arc<ModuleMask> {
        Arc::new(ModuleMask::from_ids(owners))
    }

    fn definition(rhs: &str) -> (ModuleDriver, Lexicon) {
        let mut driver = ModuleDriver::from_imports(1, mask(&[1]), &[]).unwrap();
        let mut lexicon = Lexicon::builtins();
        check_snippet(
            &mut driver,
            &mut lexicon,
            &format!(
                r"\begin{{definition}}\label{{slot_def}} $\slotconstant = {rhs}$. \end{{definition}}"
            ),
        )
        .unwrap();
        (driver, lexicon)
    }

    fn prove(driver: &mut ModuleDriver, lexicon: &mut Lexicon) {
        check_snippet(
            driver,
            lexicon,
            r"\begin{theorem}\label{slot_eq} $\slotconstant = \emptyset$. \end{theorem}
              \begin{proof} Follows by \obv{slot_def}. \end{proof}",
        )
        .unwrap();
    }

    #[test]
    fn module_artifacts_require_matching_imports_in_full_and_seeded_workers() {
        let (driver, mut lexicon) = definition(r"\emptyset");
        let (base, seed) = driver.finish_module_with_seed().unwrap();
        let (other, _) = definition(r"\{\emptyset\}");
        let (other, other_seed) = other.finish_module_with_seed().unwrap();
        let mut derived = ModuleDriver::from_imports(2, mask(&[1, 2]), &[&base]).unwrap();
        prove(&mut derived, &mut lexicon);
        let (derived, derived_seed) = derived.finish_module_with_seed().unwrap();
        let visible = mask(&[1, 2, 3]);
        let full =
            |imports: &[&ModuleArtifact]| ModuleDriver::from_imports(3, visible.clone(), imports);
        let seeded = |seed| {
            ModuleDriver::from_seed_and_deltas(3, visible.clone(), Arc::new(seed), &[&derived])
        };
        assert!(full(&[&derived, &base.clone()])
            .unwrap()
            .facts()
            .contains_key("slot_eq"));
        assert!(seeded(seed).unwrap().facts().contains_key("slot_eq"));
        assert!(matches!(
            full(&[&derived]),
            Err(CheckingError::ModuleArtifact(_))
        ));
        assert!(matches!(
            full(&[&other, &derived]),
            Err(CheckingError::ModuleArtifact(_))
        ));
        assert!(matches!(
            seeded(other_seed),
            Err(CheckingError::ModuleArtifact(_))
        ));
        assert!(
            ModuleDriver::from_seed_and_deltas(1, visible, Arc::new(derived_seed), &[]).is_err()
        );
    }

    #[test]
    fn module_artifacts_pin_sequential_writes_and_protect_imported_owners() {
        let (mut driver, mut lexicon) = definition(r"\emptyset");
        let base = driver.clone().finish_module().unwrap();
        let mut branch = driver.clone();
        branch.check_blocks(&[], false).unwrap();
        let changed = branch.finish_module().unwrap();
        driver.enter_module(2, &[1, 2]).unwrap();
        prove(&mut driver, &mut lexicon);
        let derived = driver.finish_module().unwrap();
        let full = |base: &ModuleArtifact| {
            ModuleDriver::from_imports(3, mask(&[1, 2, 3]), &[base, &derived])
        };
        assert!(full(&changed).is_err());
        let mut consumer = full(&base).unwrap();
        consumer.enter_module(1, &[1]).unwrap();
        assert!(consumer.clone().finish_module().is_err());
        assert!(consumer.check_blocks(&[], false).is_err());
    }

    #[test]
    fn module_artifacts_empty_seed_keeps_its_imports_pinned() {
        let (driver, mut lexicon) = definition(r"\emptyset");
        let base = driver.finish_module().unwrap();
        let empty = ModuleDriver::from_imports(2, mask(&[1, 2]), &[&base]).unwrap();
        let (empty, seed) = empty.finish_module_with_seed().unwrap();
        let mut derived =
            ModuleDriver::from_seed_and_deltas(3, mask(&[1, 2, 3]), Arc::new(seed), &[]).unwrap();
        prove(&mut derived, &mut lexicon);
        let derived = derived.finish_module().unwrap();
        let visible = mask(&[1, 2, 3, 4]);
        let import =
            |imports: &[&ModuleArtifact]| ModuleDriver::from_imports(4, visible.clone(), imports);
        import(&[&base, &empty, &derived]).unwrap();
        assert!(import(&[&empty, &derived]).is_err());
    }

    #[test]
    fn module_artifacts_keep_one_edge_per_step_of_a_seeded_chain() {
        let owners: Vec<_> = (1..=32).collect();
        let (driver, _) = definition(r"\emptyset");
        let (first, mut seed) = driver.finish_module_with_seed().unwrap();
        let mut exports = vec![first];
        for (i, &owner) in owners.iter().enumerate().skip(1) {
            let mut next =
                ModuleDriver::from_seed_and_deltas(owner, mask(&owners[..=i]), Arc::new(seed), &[])
                    .unwrap();
            next.check_blocks(&[], false).unwrap();
            let (local, next_seed) = next.finish_module_with_seed().unwrap();
            assert_eq!(local.state.publication.parents.len(), 1);
            assert_eq!(local.state.publication.parents[0].0, owner - 1);
            exports.push(local);
            seed = next_seed;
        }
        let all = exports.iter().rev().collect::<Vec<_>>();
        let visible = mask(&(1..=33).collect::<Vec<_>>());
        ModuleDriver::from_imports(33, visible.clone(), &all).unwrap();
        assert!(ModuleDriver::from_imports(33, visible, &all[..31]).is_err());
    }

    #[test]
    fn siblings_with_the_same_label_can_be_imported_independently() {
        let mut d = ModuleDriver::new();
        for owner in 1..=2 {
            d.enter_module(owner, &[owner]).unwrap();
            check_snippet(
                &mut d,
                &mut Lexicon::builtins(),
                r"\begin{theorem}\label{foo} $\emptyset=\emptyset$. \end{theorem}",
            )
            .unwrap();
            let sibling = d.clone().finish_module().unwrap();
            assert!(sibling.state.publication.parents.is_empty());
            ModuleDriver::from_imports(3, mask(&[owner, 3]), &[&sibling]).unwrap();
        }
    }

    #[test]
    fn sequential_publications_retain_written_dependencies_only() {
        let mut d = ModuleDriver::new();
        let mut lex = Lexicon::builtins();
        d.enter_module(1, &[1]).unwrap();
        check_snippet(
            &mut d,
            &mut lex,
            r"\begin{axiom}\label{aaa} For all $x,y$ we have $x\in y$. \end{axiom}",
        )
        .unwrap();
        let (a, seed) = d.clone().finish_module_with_seed().unwrap();
        d.enter_module(2, &[2]).unwrap();
        check_snippet(
            &mut d,
            &mut lex,
            r"\begin{theorem}\label{bbb} $\emptyset=\emptyset$. \end{theorem}",
        )
        .unwrap();
        assert!(d.clone().finish_module_with_seed().is_err());
        let b = d.clone().finish_module().unwrap();
        ModuleDriver::from_imports(4, mask(&[2, 4]), &[&b]).unwrap();
        d.enter_module(3, &[1, 3]).unwrap();
        check_snippet(
            &mut d,
            &mut lex,
            r"\begin{theorem}\label{ccc} For all $x,y$ we have $x\in y$. \end{theorem}
           \begin{proof} Follows by \obv{aaa}. \end{proof}",
        )
        .unwrap();
        assert!(!d.authorities().get("ccc").unwrap().safety.is_clean());
        for extra in [false, true] {
            let mut branch = d.clone();
            branch.enter_module(3, &[3]).unwrap();
            if extra {
                branch.check_blocks(&[], false).unwrap();
            }
            let c = branch.finish_module().unwrap();
            assert_eq!(c.state.publication.parents.len(), 1);
            let visible = mask(&[1, 3, 4]);
            ModuleDriver::from_imports(4, visible.clone(), &[&c, &a]).unwrap();
            ModuleDriver::from_seed_and_deltas(4, visible.clone(), Arc::new(seed.clone()), &[&c])
                .unwrap();
            assert!(ModuleDriver::from_imports(4, visible, &[&c]).is_err());
            assert!(ModuleDriver::from_imports(4, mask(&[2, 3, 4]), &[&b, &c]).is_err());
        }
        d.enter_module(3, &[2, 3]).unwrap();
        d.check_blocks(&[], false).unwrap();
        let union = d.finish_module().unwrap();
        assert_eq!(union.state.publication.parents.len(), 2);
        ModuleDriver::from_imports(4, mask(&[1, 2, 3, 4]), &[&union, &b, &a]).unwrap();
    }
}
