//! Build independent, import-scoped syntax records. A broken draft must never
//! contaminate its siblings, or silently inherit another entry's lexicon.
use super::*;
use felix_syntax::{
    plan_graph_lexicons, scan_complete_verification_text, ResolvedModule, ResolvedSourceGraph,
    SourceDescriptor, SourceGraphLimits, VerificationScan,
};
use std::io::Read;

struct Input {
    text: String,
    scan: Option<VerificationScan>,
    module: Module,
    reuse: bool,
}

fn scan(path: &str, text: &str) -> Result<VerificationScan, String> {
    scan_complete_verification_text(SourceDescriptor::new(path), text)
        .map_err(|err| format!("{} {}", err.location, err.message))
}

pub(super) fn read_source(path: &Path) -> Result<String, String> {
    let meta = path.symlink_metadata().map_err(|e| e.to_string())?;
    if !storage::plain(&meta) {
        return Err(resolve::SOURCE_LINK.into());
    }
    if !meta.is_file() {
        return Err("expected a regular file".into());
    }
    let max = SourceGraphLimits::default().module_bytes;
    if meta.len() > max as u64 {
        return Err("file exceeds module budget".into());
    }
    let mut text = String::new();
    fs::File::open(path)
        .and_then(|f| f.take(max as u64 + 1).read_to_string(&mut text))
        .map_err(|e| e.to_string())?;
    if text.len() > max {
        return Err("file exceeds module budget".into());
    }
    Ok(text)
}

fn inventory(
    root: &Path,
    old: &mut HashMap<String, Module>,
) -> Result<BTreeMap<String, Input>, String> {
    let limits = SourceGraphLimits::default();
    let mut todo = vec![root.to_owned()];
    let mut inputs = BTreeMap::new();
    let mut bytes = 0;
    let mut dirs = 0;
    while let Some(dir) = todo.pop() {
        dirs += 1;
        if dirs > limits.modules {
            return Err("too many index directories".into());
        }
        for entry in fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let path = entry.map_err(|e| e.to_string())?.path();
            let meta = path.symlink_metadata().map_err(|e| e.to_string())?;
            if meta.is_dir() && storage::plain(&meta) {
                if path
                    .file_name()
                    .is_some_and(|n| n != ".git" && n != ".cache")
                {
                    todo.push(path);
                }
                continue;
            }
            if !path
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("tex"))
            {
                continue;
            }
            if inputs.len() >= limits.modules {
                return Err("too many index modules".into());
            }
            let path_name = storage::relative(root, &path)
                .ok_or_else(|| format!("invalid path {}", path.display()))?;
            let mut module = Module {
                path: path_name.clone(),
                ..Module::default()
            };
            let mut found = None;
            let mut text = String::new();
            match read_source(&path) {
                Err(e) => module.issue = e,
                Ok(data) => {
                    bytes += data.len();
                    if bytes > limits.total_bytes {
                        return Err("index source byte limit exceeded".into());
                    }
                    module.source = storage::hash(&data);
                    text = data;
                    if let Some(cached) = old
                        .get(&path_name)
                        .filter(|m| m.source == module.source && m.issue.is_empty())
                    {
                        module.imports.clone_from(&cached.imports);
                    } else {
                        match scan(&path_name, &text) {
                            Ok(s) => {
                                module.imports =
                                    s.imports.iter().map(|i| i.value.clone()).collect();
                                found = Some(s);
                            }
                            Err(error) => module.issue = error,
                        }
                    }
                }
            }
            inputs.insert(
                path_name,
                Input {
                    text,
                    scan: found,
                    module,
                    reuse: false,
                },
            );
        }
    }
    Ok(inputs)
}

/// Use a single view of the filesystem for the entire import graph.
fn order(
    inputs: &mut BTreeMap<String, Input>,
    resolver: &mut resolve::Resolver<'_>,
    old: &mut HashMap<String, Module>,
) -> Result<Vec<String>, String> {
    let mut pending = HashMap::new();
    let mut consumers = HashMap::<String, Vec<String>>::new();
    let mut ready = Vec::new();
    let paths = inputs.keys().cloned().collect::<HashSet<_>>();
    let mut count = 0;
    for (name, doc) in inputs.iter_mut() {
        count += doc.module.imports.len();
        if count > SourceGraphLimits::default().imports {
            return Err("too many import directives".into());
        }
        let result = resolver.resolve(name, &doc.module.imports, |p| paths.contains(p));
        let deps = result.paths;
        if doc.module.issue.is_empty() {
            doc.module.issue = result.issue;
        }
        for dep in &deps {
            consumers.entry(dep.clone()).or_default().push(name.clone());
        }
        if deps.is_empty() {
            ready.push(name.clone());
        }
        pending.insert(name.clone(), deps.len());
        doc.module.dependencies = deps;
    }
    let mut sorted = Vec::new();
    while let Some(name) = ready.pop() {
        pending.remove(&name);
        let module = &inputs[&name].module;
        let snapshot = storage::snapshot(
            &name,
            &module.source,
            resolver.prelude() == Some(name.as_str()),
            module
                .dependencies
                .iter()
                .map(|d| &inputs[d].module.snapshot),
        );
        if module.issue.is_empty() {
            let blocked = module
                .dependencies
                .iter()
                .find(|d| !inputs[*d].module.issue.is_empty())
                .cloned();
            if let Some(source) = blocked {
                inputs.get_mut(&name).unwrap().module.issue = format!("blocked by {source}");
            }
        }
        let doc = inputs.get_mut(&name).unwrap();
        if let Some(cached) = old.remove(&name).filter(|m| {
            m.issue.is_empty()
                && doc.module.issue.is_empty()
                && m.snapshot == snapshot
                && m.dependencies == doc.module.dependencies
        }) {
            doc.module = cached;
            doc.reuse = true;
        }
        doc.module.snapshot = snapshot;
        if let Some(importers) = consumers.remove(&name) {
            for c in importers {
                let n = pending.get_mut(&c).unwrap();
                *n -= 1;
                if *n == 0 {
                    ready.push(c);
                }
            }
        }
        sorted.push(name);
    }
    for name in pending.keys() {
        let doc = inputs.get_mut(name).unwrap();
        doc.module.issue = "import cycle or blocked by cycle".into();
        doc.module.snapshot =
            storage::snapshot(name, &doc.module.source, false, std::iter::empty::<&str>());
    }
    Ok(sorted)
}

fn parse_dirty(
    inputs: &mut BTreeMap<String, Input>,
    sorted: &[String],
    prelude: Option<&str>,
    workers: usize,
) -> Result<(), String> {
    let limits = SourceGraphLimits::default();
    loop {
        for name in sorted {
            let doc = &inputs[name];
            if doc.module.issue.is_empty() {
                if let Some(dep) = doc
                    .module
                    .dependencies
                    .iter()
                    .find(|d| !inputs[*d].module.issue.is_empty())
                {
                    let issue = format!("blocked by {dep}");
                    inputs.get_mut(name).unwrap().module.issue = issue;
                }
            }
        }
        let mut needed = HashSet::new();
        for name in sorted.iter().rev() {
            let doc = &inputs[name];
            if doc.module.issue.is_empty() && (!doc.reuse || needed.contains(name)) {
                needed.insert(name.clone());
                needed.extend(doc.module.dependencies.iter().cloned());
            }
        }
        if needed.is_empty() {
            break;
        }
        let mut chunks = 0;
        let mut tokens = 0;
        let mut modules = Vec::new();
        for name in sorted.iter().filter(|n| needed.contains(*n)) {
            let doc = inputs.get_mut(name).unwrap();
            let scan = match doc.scan.take() {
                Some(scan) => scan,
                None => scan(name, &doc.text)?,
            };
            chunks += scan.chunks.len();
            tokens += scan.chunks.iter().map(Vec::len).sum::<usize>();
            if chunks > limits.chunks || tokens > limits.tokens {
                return Err("syntax index budget exceeded".into());
            }
            modules.push(ResolvedModule {
                path: name.into(),
                canonical_path: name.into(),
                logical_path: None,
                is_prelude: prelude == Some(name.as_str()),
                imports: doc.module.dependencies.iter().map(PathBuf::from).collect(),
                scan,
                source_bytes: Vec::new(),
            });
        }
        let plans = match plan_graph_lexicons(ResolvedSourceGraph { modules }) {
            Ok(p) => p,
            Err(err) => {
                let path = err.path();
                let doc = inputs
                    .get_mut(path.to_str().ok_or("bad source name")?)
                    .ok_or("unknown lexicon source")?;
                doc.module.issue = crate::format_graph_lexicon_error(&err);
                // Retry only the unaffected component(s).
                continue;
            }
        };
        let mut batches: Vec<Vec<_>> = (0..workers).map(|_| Vec::new()).collect();
        let mut work = 0;
        for plan in plans {
            let name = plan.path().to_str().ok_or("bad source path")?;
            if inputs[name].reuse {
                continue;
            }
            let doc = inputs.get_mut(name).unwrap();
            batches[work % workers].push((
                plan,
                std::mem::take(&mut doc.module),
                std::mem::take(&mut doc.text),
            ));
            work += 1;
        }
        let updated = std::thread::scope(|scope| -> Result<Vec<Module>, String> {
            let mut tasks = Vec::new();
            for batch in batches.into_iter().filter(|b| !b.is_empty()) {
                let task = std::thread::Builder::new()
                    .stack_size(32 << 20)
                    .spawn_scoped(scope, move || {
                        let mut completed = Vec::new();
                        for (plan, mut module, text) in batch {
                            let ast = match plan.parse_chunks() {
                                Ok(blocks) => Some(blocks),
                                Err((idx, err)) => {
                                    module.issue = crate::format_parse_chunk_error(
                                        plan.path(),
                                        idx,
                                        &plan.scan().chunks[idx],
                                        &err,
                                    );
                                    None
                                }
                            };
                            extract::extract(
                                &mut module,
                                &text,
                                plan.scan(),
                                ast.as_deref(),
                                plan.chunk_deltas(),
                            );
                            completed.push(module);
                        }
                        completed
                    })
                    .map_err(|e| e.to_string())?;
                tasks.push(task);
            }
            let mut completed = Vec::new();
            for task in tasks {
                completed.extend(task.join().map_err(|_| "parser worker failed")?);
            }
            Ok(completed)
        })?;
        for module in updated {
            let slot = inputs.get_mut(&module.path).unwrap();
            slot.module = module;
        }
        break;
    }
    for name in sorted {
        let doc = &inputs[name];
        if doc.module.issue.is_empty() {
            if let Some(dep) = doc
                .module
                .dependencies
                .iter()
                .find(|d| !inputs[*d].module.issue.is_empty())
            {
                let issue = format!("blocked by {dep}");
                inputs.get_mut(name).unwrap().module.issue = issue;
            }
        }
    }
    for (name, doc) in inputs.iter_mut() {
        if !doc.module.issue.is_empty() && doc.module.declarations.is_empty() {
            if let Ok(scan) = scan(name, &doc.text) {
                extract::extract(&mut doc.module, &doc.text, &scan, None, &[]);
            }
        }
    }
    Ok(())
}

pub(super) fn build(
    root: &Path,
    refresh: bool,
    workers: usize,
) -> Result<(Vec<Module>, usize), String> {
    let mut old = if refresh {
        storage::read::<Vec<Module>>(root, storage::CATALOG)
            .unwrap_or_default()
            .into_iter()
            .map(|m| (m.path.clone(), m))
            .collect()
    } else {
        HashMap::new()
    };
    let mut inputs = inventory(root, &mut old)?;
    let mut resolver = resolve::Resolver::new(root);
    let sorted = order(&mut inputs, &mut resolver, &mut old)?;
    parse_dirty(&mut inputs, &sorted, resolver.prelude(), workers)?;
    let reused = inputs.values().filter(|d| d.reuse).count();
    let modules = inputs
        .into_values()
        .map(|doc| doc.module)
        .collect::<Vec<_>>();
    storage::write(root, storage::CATALOG, &modules).map_err(|e| e.to_string())?;
    Ok((modules, reused))
}
