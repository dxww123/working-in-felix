//! Shared graph identity, module order and import visibility for both exports.
//! Only full exports retain dependency texts. Preview keeps display comments by line.
use super::*;
use crate::source_identity::{source_graph_id, SOURCE_GRAPH_V1};

pub(super) enum Scope {
    Entry,
    Graph,
}

pub(super) struct DocSource {
    pub id: String,
    pub tex_path: String,
    pub canonical_path: PathBuf,
    pub imports: Vec<usize>,
    pub is_prelude: bool,
    pub text: String,
    pub display_comments: Vec<(usize, String)>,
}

pub(super) struct DocPlan {
    pub graph_id: String,
    pub editor_sources: Option<String>,
    pub sources: Vec<DocSource>,
    pub plans: Vec<PlannedModuleLexicon>,
}

impl DocPlan {
    pub fn new(graph: ResolvedSourceGraph, scope: Scope) -> Result<Self, ExportError> {
        let root = module_root(&graph.modules)?;
        let paths = module_rel_paths(
            graph.modules.iter().map(|m| m.canonical_path.as_path()),
            root,
        )?;
        let metadata = crate::module_pipeline::prepare_sources(&graph, SOURCE_GRAPH_V1);
        let graph_id = source_graph_id(&metadata);
        let editor_sources = match scope {
            Scope::Entry => crate::source_identity::editor_sources(&metadata),
            Scope::Graph => None,
        };
        let count = paths.len();
        let mut sources = Vec::with_capacity(count);
        let mut graph = graph;
        for ((module, (id, tex_path)), source) in graph.modules.iter_mut().zip(paths).zip(metadata)
        {
            let bytes = std::mem::take(&mut module.source_bytes);
            let mut display_comments = Vec::new();
            let text = if matches!(scope, Scope::Graph) || sources.len() + 1 == count {
                String::from_utf8(bytes)
                    .map_err(|e| format!("doc-ir invalid source encoding: {e}"))?
            } else {
                let body = std::str::from_utf8(&bytes)
                    .map_err(|e| format!("doc-ir invalid source encoding: {e}"))?;
                if body.contains("@render") {
                    display_comments = display::directives(body)
                        .map(|(line, d)| (line, d.to_owned()))
                        .collect();
                }
                String::new()
            };
            sources.push(DocSource {
                id,
                tex_path,
                canonical_path: module.canonical_path.clone(),
                imports: source.direct_imports,
                is_prelude: module.is_prelude,
                text,
                display_comments,
            });
        }
        let plans = match plan_graph_lexicons(graph) {
            Ok(plans) => plans,
            Err(error) => {
                let captured = match scope {
                    Scope::Graph => sources
                        .into_iter()
                        .map(|s| (s.canonical_path, s.text.into_bytes()))
                        .collect(),
                    Scope::Entry => Vec::new(),
                };
                return Err(ExportError::Lexicon {
                    error: Box::new(error),
                    sources: captured,
                });
            }
        };
        Ok(Self {
            graph_id,
            editor_sources,
            sources,
            plans,
        })
    }
}

impl DocSource {
    pub fn import_ids(&self, sources: &[Self]) -> Vec<String> {
        self.imports
            .iter()
            .map(|&index| sources[index].id.clone())
            .collect()
    }
}
