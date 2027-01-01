use super::*;

pub(crate) struct ModuleSource {
    pub(crate) path: PathBuf,
    pub(crate) prelude: bool,
    pub(crate) path_hash: ContentHash,
    pub(crate) path_hash_hex: String,
    pub(crate) source_hash: ContentHash,
    pub(crate) direct_imports: Vec<usize>,
    pub(crate) key: ContentHash,
}

/// Logical names are shared by cold and warm checking. Certificate keys,
/// editor snapshots and index records retain the physical source identity.
pub(crate) fn logical_paths(graph: &ResolvedSourceGraph) -> Vec<Option<ContentHash>> {
    graph
        .modules
        .iter()
        .map(|module| {
            let path = module.logical_path.as_ref()?;
            Some(ContentHash::sha256(path.as_os_str().as_encoded_bytes()))
        })
        .collect()
}

/// A direct import's key already covers its transitive imports. Compute each
/// key once from the scanner's exact bytes and ordered, resolved edges. Missing
/// provenance disables reuse in that branch without invalidating its siblings.
pub(crate) fn portable_keys(
    sources: &[ModuleSource],
    tag: &[u8],
    paths: &[Option<ContentHash>],
) -> Vec<Option<ContentHash>> {
    let mut context = felix_store::Sha256::new();
    context.update(b"felix-verified-exports-v1\0");
    context.update(&felix_store::STORE_EPOCH.to_be_bytes());
    context.update(tag);
    let context = context.finalize();
    let mut keys: Vec<Option<ContentHash>> = Vec::with_capacity(sources.len());
    for (i, source) in sources.iter().enumerate() {
        let key = paths.get(i).copied().flatten().and_then(|path| {
            let mut digest = felix_store::Sha256::new();
            digest.update(&context.0);
            digest.update(&path.0);
            digest.update(&[source.prelude as u8]);
            digest.update(&source.source_hash.0);
            digest.update(&(source.direct_imports.len() as u64).to_be_bytes());
            for &dependency in &source.direct_imports {
                digest.update(&keys.get(dependency).copied().flatten()?.0);
            }
            Some(digest.finalize())
        });
        keys.push(key);
    }
    keys
}

pub(crate) fn prepare_sources(graph: &ResolvedSourceGraph, tag: &[u8]) -> Vec<ModuleSource> {
    let indices: HashMap<_, _> = graph
        .modules
        .iter()
        .enumerate()
        .map(|(index, module)| (&module.canonical_path, index))
        .collect();
    let n_mods = graph.modules.len();
    let mut modules: Vec<ModuleSource> = Vec::with_capacity(n_mods);
    for module in &graph.modules {
        let direct_imports: Vec<_> = module.imports.iter().map(|path| indices[path]).collect();
        let dependencies: Vec<_> = direct_imports
            .iter()
            .map(|&dependency| modules[dependency].key)
            .collect();
        let prelude = module.is_prelude;
        // Preserve all native path bytes, including non-UTF-8 Unix filenames, and reuse
        // these digests for `compute_graph_stamp_key_from_sources` (`R13-G7-P3-1`).
        let path_hash = ContentHash::sha256(module.canonical_path.as_os_str().as_encoded_bytes());
        let path_hash_hex = path_hash.to_hex();
        let source_hash = ContentHash::sha256(&module.source_bytes);
        let key = module_artifact_key(
            tag,
            &path_hash_hex,
            0, // runtime owner is deliberately excluded from the stable key
            prelude,
            source_hash,
            &dependencies,
        );
        modules.push(ModuleSource {
            path: module.path.clone(),
            prelude,
            path_hash,
            path_hash_hex,
            source_hash,
            direct_imports,
            key,
        });
    }
    modules
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::Path;

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> Self {
            let root = std::env::temp_dir().join(format!(
                "felix-paths-{}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos()
            ));
            fs::create_dir(&root).unwrap();
            Self(root)
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn keys(entry: &Path) -> Vec<Option<ContentHash>> {
        let graph = resolve_source_graph(entry).unwrap();
        let sources = prepare_sources(&graph, b"policy");
        portable_keys(&sources, b"policy", &logical_paths(&graph))
    }

    #[test]
    fn portable_keys_follow_actual_mounts_and_resolved_imports() {
        let fixture = Fixture::new();
        let workspace = fixture.0.join("first");
        let a = workspace.join("library");
        let b = fixture.0.join("second");
        for root in [&a, &b] {
            fs::create_dir_all(root).unwrap();
            fs::write(root.join("prelude.tex"), "").unwrap();
            fs::write(root.join("lemma.tex"), "").unwrap();
            fs::write(root.join("entry.tex"), "\\import{lemma.tex}\n").unwrap();
        }
        let left = a.join("entry.tex");
        let right = b.join("entry.tex");
        let baseline = keys(&left);
        assert_eq!(baseline.len(), 3);
        assert!(baseline.iter().all(Option::is_some));
        assert_eq!(baseline, keys(&right));
        // Same spelling and bytes but a different resolved origin. The old
        // file remains unchanged when a higher-priority import appears.
        fs::rename(a.join("lemma.tex"), workspace.join("lemma.tex")).unwrap();
        let sibling = keys(&left);
        assert_eq!(baseline[0], sibling[0]);
        assert_ne!(baseline[1], sibling[1]);
        assert_ne!(baseline[2], sibling[2]);
        fs::write(a.join("lemma.tex"), "").unwrap();
        assert_eq!(baseline, keys(&left));
        // Standalone files don't require any marker in an ancestor.
        for root in [&a, &b] {
            fs::remove_file(root.join("prelude.tex")).unwrap();
        }
        assert_eq!(keys(&left), keys(&right));
        assert_eq!(keys(&left).len(), 2);
    }

    #[test]
    fn portable_keys_bind_order_role_and_transitive_versions() {
        let fixture = Fixture::new();
        let write = |file: &str, text: &str| fs::write(fixture.0.join(file), text).unwrap();
        write("base.tex", "");
        write("left.tex", "\\import{base.tex}\n");
        write("right.tex", "");
        write("entry.tex", "\\import{left.tex}\n\\import{right.tex}\n");
        let entry = fixture.0.join("entry.tex");
        let graph = resolve_source_graph(&entry).unwrap();
        let paths = logical_paths(&graph);
        let mut sources = prepare_sources(&graph, b"policy");
        let baseline = portable_keys(&sources, b"policy", &paths);
        assert_eq!(baseline.len(), 4);
        assert!(baseline.iter().all(Option::is_some));
        assert_ne!(baseline[0], baseline[2]);
        let policy = portable_keys(&sources, b"other policy", &paths);
        assert!(policy.iter().zip(&baseline).all(|(a, b)| a != b));
        let mut missing = paths.clone();
        missing[0] = None;
        assert_eq!(
            portable_keys(&sources, b"policy", &missing),
            vec![None, None, baseline[2], None],
        );
        sources[3].direct_imports.reverse();
        assert_ne!(baseline[3], portable_keys(&sources, b"policy", &paths)[3]);
        sources[3].direct_imports.reverse();
        sources[0].prelude = true;
        assert_ne!(baseline[3], portable_keys(&sources, b"policy", &paths)[3]);
        write("base.tex", "% changed\n");
        let changed = keys(&entry);
        assert_ne!(baseline[0], changed[0]);
        assert_ne!(baseline[1], changed[1]);
        assert_eq!(baseline[2], changed[2]);
        assert_ne!(baseline[3], changed[3]);
        write("base.tex", "");
        assert_eq!(baseline, keys(&entry));
    }
}
