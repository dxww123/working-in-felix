//! Resolve each candidate once per index operation. The filesystem selects
//! names and precedence. The catalog can only attest whether a selected name
//! has already been indexed. It cannot make an absent file present.
use super::*;
use felix_syntax::source_graph::{candidate_entry_metadata, library_import_candidates};
use std::io::ErrorKind;

type Entry = Result<Option<String>, String>;
pub(super) const SOURCE_LINK: &str = "source link excluded";

/// Do not inspect a target below a link or reparse point. Only a genuinely
/// absent candidate (including a plain directory) permits the next fallback.
fn entry(root: &Path, candidate: &Path) -> Entry {
    let outside = || "outside the library index root".to_owned();
    let relative = storage::relative(root, candidate).ok_or_else(outside)?;
    let mut parent = root.to_path_buf();
    for dir in Path::new(&relative).parent().ok_or_else(outside)?.iter() {
        parent.push(dir);
        match fs::symlink_metadata(&parent) {
            Ok(meta) if !storage::plain(&meta) => return Err("directory link excluded".into()),
            Ok(meta) if !meta.is_dir() => return Ok(None),
            Ok(_) => {}
            Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
                return Ok(None)
            }
            Err(e) => return Err(format!("inaccessible directory: {e}")),
        }
    }
    let Some(meta) =
        candidate_entry_metadata(candidate).map_err(|e| format!("inaccessible candidate: {e}"))?
    else {
        return Ok(None);
    };
    if !storage::plain(&meta) || !meta.is_file() {
        return Err(SOURCE_LINK.into());
    }
    // Resolve using the host volume. Case folding strings would conflate
    // distinct paths on case-sensitive volumes, inode keys would collapse
    // separate hard-link names. Neither belongs in a persistent snapshot.
    let path = candidate
        .canonicalize()
        .map_err(|e| format!("inaccessible candidate: {e}"))?;
    storage::relative(root, &path).map(Some).ok_or_else(outside)
}

pub(super) struct Resolver<'a> {
    root: &'a Path,
    entries: HashMap<PathBuf, Entry>,
    prelude: Entry,
}

#[derive(Default)]
pub(super) struct Resolution {
    pub paths: Vec<String>,
    pub issue: String,
    pub needs_refresh: bool,
}

impl<'a> Resolver<'a> {
    pub fn new(root: &'a Path) -> Self {
        let path = root.join("prelude.tex");
        let prelude = entry(root, &path);
        Self {
            root,
            entries: HashMap::from([(path, prelude.clone())]),
            prelude,
        }
    }

    pub fn prelude(&self) -> Option<&str> {
        self.prelude.as_ref().ok()?.as_deref()
    }

    pub fn name(&mut self, path: PathBuf) -> Entry {
        self.entries
            .entry(path)
            .or_insert_with_key(|p| entry(self.root, p))
            .clone()
    }

    pub fn unchanged(&mut self, module: &Module) -> bool {
        let path = self.root.join(&module.path);
        // Validate untrusted catalog paths before inspecting any file. Also
        // notice case-only renames even when the old spelling still opens.
        if storage::relative(self.root, &path).as_ref() != Some(&module.path) {
            return false;
        }
        // An unreadable input records a failed row with no source digest.
        // Repeating the same failure is stable. Recovery requires refresh.
        let same_failure = |reason: String| module.source.is_empty() && module.issue == reason;
        match self.name(path.clone()) {
            Ok(Some(actual)) if actual == module.path => build::read_source(&path)
                .map_or_else(same_failure, |s| storage::hash(s) == module.source),
            Ok(_) => false,
            Err(reason) => same_failure(reason),
        }
    }

    fn import(&mut self, name: &str, raw: &str) -> Result<String, String> {
        let paths = library_import_candidates(self.root, &self.root.join(name), raw)
            .map_err(|_| "invalid path".to_owned())?;
        if paths.is_empty() {
            return Err("outside the library index root".into());
        }
        for candidate in paths {
            if let Some(actual) = self.name(candidate)? {
                return Ok(actual);
            }
        }
        Err("missing file".into())
    }

    pub fn resolve(
        &mut self,
        name: &str,
        imports: &[String],
        indexed: impl Fn(&str) -> bool,
    ) -> Resolution {
        let mut resolution = Resolution::default();
        if self.prelude() == Some(name) {
            if !imports.is_empty() {
                resolution.issue = "prelude cannot import modules".into();
            }
            return resolution;
        }
        let mut seen = HashSet::new();
        let mut include = |raw: &str, result: Result<String, String>| {
            let problem = match result {
                Ok(path) if !indexed(&path) => {
                    resolution.needs_refresh = true;
                    format!("{path} is not indexed, refresh required")
                }
                Ok(path) => {
                    if seen.insert(path.clone()) {
                        resolution.paths.push(path);
                    }
                    return;
                }
                Err(reason) => reason,
            };
            if resolution.issue.is_empty() {
                resolution.issue = format!("import {raw}: {problem}");
            }
        };
        if let Some(result) = self.prelude.clone().transpose() {
            include("prelude.tex", result);
        }
        for raw in imports {
            include(raw, self.import(name, raw));
        }
        resolution
    }
}
