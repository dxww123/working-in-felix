//! Preview and full export share the same lowering and serialization.
use super::*;

pub(super) struct RenderedModule {
    entry: ManifestModuleEntry,
    graph_id: Option<String>,
    pub editor_sources: Option<String>,
    pub items: Vec<ModuleItemIr>,
    pub templates: Vec<display::Rule>,
}

impl RenderedModule {
    pub fn lower(
        module: &DocSource,
        imports: Vec<String>,
        text: &str,
        blocks: &[SourceBlock],
        symbols: &mut ModuleSymbols,
        graph_id: Option<&str>,
    ) -> Result<Self, ExportError> {
        let (items, declarations) =
            lower_module(&module.id, module.is_prelude, text, blocks, symbols)?;
        let title = module_title(&items, &module.tex_path);
        let mut templates = display::local(&module.id, text, blocks);
        if module.is_prelude {
            templates.extend(display::primitives(Some((&module.id, symbols))));
        }
        Ok(Self {
            entry: ManifestModuleEntry {
                id: module.id.clone(),
                path: module.tex_path.clone(),
                file: format!("modules/{}.json", module.id),
                title,
                is_prelude: module.is_prelude,
                declarations,
                imports,
            },
            graph_id: graph_id.map(str::to_owned),
            editor_sources: None,
            templates,
            items,
        })
    }

    /// The entry is a standalone preview in both export modes. Keep
    /// dependency rules once, in graph order, without copying them to
    /// every intermediate module.
    pub fn complete_entry(&mut self, mut imports: Vec<display::Rule>) {
        imports.append(&mut self.templates);
        imports.extend(display::primitives(None));
        self.templates = imports;
    }

    pub fn write_json(
        &self,
        writer: impl Write,
        authority: Option<AuthoritySummary>,
    ) -> io::Result<()> {
        let mut w = JsonWriter::new(writer);
        let module = &self.entry;
        w.raw("{")?;
        w.kv_str("schema", DOC_IR_SCHEMA, true)?;
        w.kv_str("id", &module.id, false)?;
        w.kv_str("path", &module.path, false)?;
        w.kv_str("title", &module.title, false)?;
        w.kv_bool("is_prelude", module.is_prelude, false)?;
        if let Some(id) = &self.graph_id {
            w.kv_str("source_graph_id", id, false)?;
        }
        if let Some(files) = &self.editor_sources {
            w.raw(",\"source_files\":")?;
            w.raw(files)?;
        }
        w.authority(authority)?;
        display::write(&mut w, &self.templates)?;
        w.raw(",\"imports\":[")?;
        for (idx, imp) in module.imports.iter().enumerate() {
            if idx > 0 {
                w.raw(",")?;
            }
            w.str(imp)?;
        }
        w.raw("],\"items\":[")?;
        for (idx, item) in self.items.iter().enumerate() {
            if idx > 0 {
                w.raw(",")?;
            }
            write_module_item(&mut w, item)?;
        }
        w.raw("]}\n")?;
        w.flush()
    }

    pub fn stage(
        self,
        out_dir: &Path,
        authority: Option<AuthoritySummary>,
    ) -> Result<ManifestModuleEntry, String> {
        let json_path = out_dir.join(&self.entry.file);
        if let Some(parent) = json_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {e}", clean_path_string(parent)))?;
        }
        let file = File::create_new(&json_path)
            .map_err(|e| format!("failed to create {}: {e}", clean_path_string(&json_path)))?;
        self.write_json(BufWriter::new(file), authority)
            .map_err(|e| format!("failed to write {}: {e}", clean_path_string(&json_path)))?;
        Ok(self.entry)
    }
}
