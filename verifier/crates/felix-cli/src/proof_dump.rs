//! Export unproved obligations for diagnosis only.
use felix_provers::PreparedVerificationRequest;
use std::path::PathBuf;

/// Read options once, before starting any worker or either half of a trial.
#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub(crate) struct OptionalDumps {
    pub failed: Option<PathBuf>,
    pub native: Option<PathBuf>,
}

const FAILED: &str = "FELIX_DUMP_FAILED_DIR";
const NATIVE: &str = "FELIX_DUMP_NATIVE_DIR";

impl OptionalDumps {
    pub fn from_env() -> Self {
        Self {
            failed: std::env::var_os(FAILED).map(PathBuf::from),
            native: std::env::var_os(NATIVE)
                .filter(|p| !p.is_empty())
                .map(PathBuf::from),
        }
    }

    pub fn requested(&self) -> bool {
        self.failed.is_some() || self.native.is_some()
    }

    pub fn validated(&self, opts: &crate::CliOptions) -> Self {
        if opts.output.is_trial() {
            return Self::default();
        }
        Self {
            failed: self
                .failed
                .as_ref()
                .filter(|_| opts.dump_dir.is_none())
                .and_then(|dir| destination(opts, FAILED, dir)),
            native: self
                .native
                .as_ref()
                .and_then(|dir| destination(opts, NATIVE, dir)),
        }
    }
}

fn destination(opts: &crate::CliOptions, flag: &str, dir: &std::path::Path) -> Option<PathBuf> {
    let store = opts.store_dir.as_deref();
    let validated = crate::validate_output_dir(flag, dir, store).and_then(|path| {
        if let Some(doc) = &opts.emit_doc_ir {
            crate::ensure_disjoint(flag, &path, "--emit-doc-ir", doc)?;
        }
        Ok(path)
    });
    match validated {
        Ok(dir) => Some(dir),
        Err(error) => {
            diagnostic!("warning: {flag}: {error}");
            None
        }
    }
}

pub(crate) fn write_new_dump(path: PathBuf, text: &str) -> std::io::Result<()> {
    use std::io::Write;
    std::fs::File::create_new(path)?.write_all(text.as_bytes())
}

pub(crate) fn tiers(
    request: &PreparedVerificationRequest,
) -> impl Iterator<Item = &PreparedVerificationRequest> {
    std::iter::successors(Some(request), |r| r.fallback.as_deref())
}

pub(crate) fn dump_request(
    dir: &std::path::Path,
    module: usize,
    index: usize,
    marker: &str,
    request: &PreparedVerificationRequest,
) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    let slug = safe_marker(marker);
    for (depth, tier) in tiers(request).enumerate() {
        let prefix = if depth == 0 {
            String::new()
        } else {
            format!("fb{depth}_")
        };
        write_new_dump(
            dir.join(format!("{module}_{index}_{prefix}{slug}.p")),
            &tier.problem_text,
        )?;
    }
    Ok(())
}

const MAX_SAFE_MARKER_BYTES: usize = 120;

pub(crate) fn safe_marker(marker: &str) -> String {
    marker
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .take(MAX_SAFE_MARKER_BYTES)
        .collect()
}
