//! Bind views to the ordered source graph captured by the scanner. Only a
//! separate verification snapshot also binds policy and the executable.
use crate::module_pipeline::ModuleSource;
use felix_store::{graph_stamp_key_with_tag, ContentHash, Sha256};

pub(crate) const SOURCE_GRAPH_V1: &[u8] = b"felix-source-graph-v1";

/// Use the metadata prepared before moving source bytes out of the graph.
/// Ordered edges are part of the digest even if file bytes match.
pub(crate) fn source_graph_id(sources: &[ModuleSource]) -> String {
    compute_graph_stamp_key_from_sources(sources, SOURCE_GRAPH_V1).to_hex()
}

/// Source paths are opt-in. Both editor operations report the same ordered
/// inventory from the captured bytes, without a second read of the workspace.
pub(crate) fn editor_sources(sources: &[ModuleSource]) -> Option<String> {
    use crate::diagnostics::{array, q};
    crate::env_flag_enabled("FELIX_EDITOR_SOURCES").then(|| {
        array(sources.iter().map(|source| {
            format!(
                "[{},{}]",
                q(&crate::clean_path_string(&source.path)),
                q(&source.source_hash.to_hex())
            )
        }))
    })
}

pub(super) fn compute_graph_stamp_key_from_sources(
    sources: &[ModuleSource],
    tag: &[u8],
) -> ContentHash {
    let mut modules = Vec::with_capacity(sources.len());
    for module in sources {
        let mut hasher = Sha256::new();
        hasher.update(b"felix-graph-module-v2\0");
        hasher.update(&module.source_hash.0);
        hasher.update(&(module.direct_imports.len() as u64).to_be_bytes());
        for &dep_idx in &module.direct_imports {
            hasher.update(&sources[dep_idx].path_hash.0);
        }
        modules.push((
            module.path_hash_hex.as_str(),
            module.prelude,
            hasher.finalize(),
        ));
    }
    graph_stamp_key_with_tag(tag, &modules)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::module_pipeline::prepare_sources;
    use felix_syntax::{
        scan_complete_verification_text, ResolvedModule, ResolvedSourceGraph, SourceDescriptor,
    };

    #[test]
    fn source_graph_id_binds_paths_bytes_and_ordered_edges_but_excludes_policy() {
        let module = |name: &str| ResolvedModule {
            path: name.into(),
            canonical_path: name.into(),
            logical_path: None,
            is_prelude: false,
            imports: Vec::new(),
            source_bytes: Vec::new(),
            scan: scan_complete_verification_text(SourceDescriptor::new(name), "").unwrap(),
        };
        let mut graph = ResolvedSourceGraph {
            modules: vec![module("a.tex"), module("b.tex"), module("entry.tex")],
        };
        graph.modules[2].imports = vec!["a.tex".into(), "b.tex".into()];
        let id = |g: &ResolvedSourceGraph| source_graph_id(&prepare_sources(g, SOURCE_GRAPH_V1));
        let expected = id(&graph);
        assert_eq!(
            expected,
            source_graph_id(&prepare_sources(&graph, b"other policy"))
        );
        graph.modules[2].imports.reverse();
        assert_ne!(expected, id(&graph));
        graph.modules[2].imports.reverse();
        graph.modules[0].source_bytes.push(b' ');
        assert_ne!(expected, id(&graph));
        graph.modules[0].source_bytes.clear();
        graph.modules[0].canonical_path = "renamed.tex".into();
        graph.modules[2].imports[0] = "renamed.tex".into();
        assert_ne!(expected, id(&graph));
    }
}
