use super::*;

/// Read permissions and publication are independent. In particular the
/// fresh path must build the exact same records without consulting old ones.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CacheMode {
    Disabled,
    Normal,
    Replay,
    Fresh,
}

impl CacheMode {
    pub(crate) fn reads_exports(self) -> bool {
        self == Self::Normal
    }

    pub(crate) fn reads_certificates(self) -> bool {
        matches!(self, Self::Normal | Self::Replay)
    }

    pub(crate) fn writes(self) -> bool {
        self != Self::Disabled
    }

    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::Normal => "normal",
            Self::Replay => "replay",
            Self::Fresh => "fresh",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CliOptions {
    pub(crate) input: PathBuf,
    #[cfg(feature = "guidance")]
    pub(crate) model: Option<felix_guidance::Model>,
    pub(crate) output: diagnostics::Options,
    pub(crate) scan_only: bool,
    pub(crate) parse_only: bool,
    pub(crate) store_dir: Option<PathBuf>,
    pub(crate) store_report: bool,
    pub(crate) refresh: bool,
    pub(crate) mode: CacheMode,
    pub(crate) jobs: usize,
    pub(crate) module_jobs: Option<usize>,
    pub(crate) dump_dir: Option<PathBuf>,
    pub(crate) optional_dumps: proof_dump::OptionalDumps,
    pub(crate) emit_doc_ir: Option<PathBuf>,
}

impl CliOptions {
    pub(crate) fn cache_mode(&self) -> CacheMode {
        if self.scan_only
            || self.parse_only
            || self.output.is_trial()
            || (self.dump_dir.is_some() && self.mode != CacheMode::Fresh)
        {
            CacheMode::Disabled
        } else if self.mode == CacheMode::Normal
            && self.output.json
            && env_flag_enabled("FELIX_VERIFICATION_LEDGER")
        {
            // Ledger evidence always comes from a source-driven check.
            CacheMode::Replay
        } else {
            self.mode
        }
    }

    pub(crate) fn effective_module_jobs(&self) -> usize {
        self.module_jobs.unwrap_or(self.jobs)
    }

    pub(crate) fn workers(&self) -> usize {
        match self.effective_module_jobs() {
            0 => std::thread::available_parallelism().map_or(1, usize::from),
            count => count,
        }
    }
}

pub(crate) fn parse_args_from<I, S>(iter: I) -> Result<Option<CliOptions>, String>
where
    I: IntoIterator<Item = S>,
    S: Into<OsString>,
{
    let mut args = iter.into_iter().map(Into::into);
    let mut input: Option<PathBuf> = None;
    #[cfg(feature = "guidance")]
    let (mut model_path, mut model_policy) = (None, None);
    let mut output = diagnostics::Options::default();
    let mut show_help = false;
    let mut show_version = false;
    let mut show_licenses = false;
    let mut after_double_dash = false;
    let mut scan_only = false;
    let mut parse_only = false;
    let mut store_dir: Option<PathBuf> = None;
    let mut store_report = false;
    let mut refresh = false;
    let mut fresh = false;
    let mut replay = false;
    let mut jobs: usize = 1;
    let mut module_jobs: Option<usize> = None;
    let mut dump_dir: Option<PathBuf> = None;
    let mut emit_doc_ir: Option<PathBuf> = None;
    let mut raw_arg_count: usize = 0;
    let mut jobs_set = false;

    let take_utf8 = |inline: Option<&str>,
                     args: &mut dyn Iterator<Item = OsString>,
                     flag: &str,
                     missing: &str|
     -> Result<String, String> {
        if let Some(val) = inline {
            return Ok(val.to_string());
        }
        let raw = args.next().ok_or_else(|| missing.to_string())?;
        raw.into_string()
            .map_err(|_| format!("{flag} value must be valid UTF-8"))
    };

    while let Some(raw_arg) = args.next() {
        raw_arg_count += 1;
        if after_double_dash {
            if input.is_some() {
                return Err(format!(
                    "unexpected extra positional argument: {}",
                    raw_arg.to_string_lossy()
                ));
            }
            input = Some(PathBuf::from(raw_arg));
            continue;
        }
        let Some(arg_str) = raw_arg.to_str() else {
            if raw_arg.as_encoded_bytes().starts_with(b"-") {
                return Err(format!("unknown option: {}", raw_arg.to_string_lossy()));
            }
            if input.is_some() {
                return Err(format!(
                    "unexpected extra positional argument: {}",
                    raw_arg.to_string_lossy()
                ));
            }
            input = Some(PathBuf::from(raw_arg));
            continue;
        };
        if arg_str == "--" {
            after_double_dash = true;
            continue;
        }
        let (flag_str, inline_val): (&str, Option<&str>) = if let Some(eq_idx) = arg_str.find('=') {
            if arg_str.starts_with("--") {
                (&arg_str[..eq_idx], Some(&arg_str[eq_idx + 1..]))
            } else {
                (arg_str, None)
            }
        } else if arg_str.len() > 2
            && (arg_str.starts_with("-j") || arg_str.starts_with("-t") || arg_str.starts_with("-m"))
        {
            (&arg_str[..2], Some(&arg_str[2..]))
        } else {
            (arg_str, None)
        };
        let reject_inline = |inline: Option<&str>, flag: &str| -> Result<(), String> {
            if inline.is_some() {
                Err(format!("option {flag} does not accept a value"))
            } else {
                Ok(())
            }
        };
        match flag_str {
            #[cfg(feature = "guidance")]
            "--model" => {
                let path = inline_val
                    .map(OsString::from)
                    .or_else(|| args.next())
                    .filter(|p| !p.is_empty())
                    .ok_or("--model requires a weights file")?;
                if model_path.replace(PathBuf::from(path)).is_some() {
                    return Err("duplicate --model".into());
                }
            }
            #[cfg(feature = "guidance")]
            "--model-policy" => {
                let value = take_utf8(
                    inline_val,
                    &mut args,
                    flag_str,
                    "--model-policy requires a value",
                )?;
                if model_policy.replace(value.parse()?).is_some() {
                    return Err("duplicate --model-policy".into());
                }
            }
            #[cfg(not(feature = "guidance"))]
            "--model" | "--model-policy" => {
                return Err("model options require a build with --features guidance".into());
            }
            "--help" | "-h" => {
                reject_inline(inline_val, flag_str)?;
                show_help = true;
            }
            "--licenses" => {
                reject_inline(inline_val, flag_str)?;
                show_licenses = true;
            }
            "--version" => {
                reject_inline(inline_val, flag_str)?;
                show_version = true;
            }
            "--diagnostic-format"
            | "--diagnostic-detail"
            | "--suggestions"
            | "--candidate"
            | "--snapshot" => {
                let value = take_utf8(
                    inline_val,
                    &mut args,
                    flag_str,
                    &format!("{flag_str} requires a value"),
                )?;
                output.set(flag_str, value)?;
            }
            "--session"
            | "--session-cache-mib"
            | "--prover"
            | "--vampire"
            | "--prover-arg"
            | "--prover-jobs"
            | "--cores"
            | "-t"
            | "--timeout"
            | "--timelimit"
            | "--time-limit"
            | "-m"
            | "--memory"
            | "--memlimit"
            | "--memory-limit"
            | "--check-render-hints" => {
                let guidance = match flag_str {
                    "--session" | "--session-cache-mib" => {
                        "Run felix FILE.tex for default disk reuse or felix --fresh FILE.tex for an independent check."
                    }
                    "--check-render-hints" => "Notation linting now runs by default.",
                    _ => "Felix uses its built-in solver by default; run felix FILE.tex without external prover flags.",
                };
                return Err(format!("{flag_str} has been removed. {guidance}"));
            }
            "--scanonly" => {
                reject_inline(inline_val, flag_str)?;
                scan_only = true;
            }
            "--parseonly" => {
                reject_inline(inline_val, flag_str)?;
                parse_only = true;
            }
            "--store-report" => {
                reject_inline(inline_val, flag_str)?;
                store_report = true;
            }
            "--refresh" => {
                reject_inline(inline_val, flag_str)?;
                refresh = true;
            }
            "--fresh" => {
                reject_inline(inline_val, flag_str)?;
                fresh = true;
            }
            "--replay" => {
                reject_inline(inline_val, flag_str)?;
                replay = true;
            }
            "--store" => {
                let dir = match inline_val {
                    Some(v) => OsString::from(v),
                    None => args.next().ok_or("--store requires a directory path")?,
                };
                if dir.is_empty() {
                    return Err("--store requires a non-empty directory path".into());
                }
                store_dir = Some(PathBuf::from(dir));
            }
            "-j" | "--jobs" => {
                let val = take_utf8(
                    inline_val,
                    &mut args,
                    flag_str,
                    "--jobs requires an integer value",
                )?;
                jobs = val
                    .parse::<usize>()
                    .map_err(|_| format!("invalid jobs count: {val}"))?;
                if jobs > 1024 {
                    return Err(format!("jobs count exceeds maximum (1024): {jobs}"));
                }
                jobs_set = true;
            }
            "--module-jobs" => {
                let val = take_utf8(
                    inline_val,
                    &mut args,
                    flag_str,
                    "--module-jobs requires an integer value",
                )?;
                let parsed = val
                    .parse::<usize>()
                    .map_err(|_| format!("invalid module-jobs count: {val}"))?;
                if parsed > 1024 {
                    return Err(format!(
                        "module-jobs count exceeds maximum (1024): {parsed}"
                    ));
                }
                module_jobs = Some(parsed);
            }
            "--dump" => {
                let dir = match inline_val {
                    Some(v) => OsString::from(v),
                    None => args.next().ok_or("--dump requires a directory path")?,
                };
                if dir.is_empty() {
                    return Err("--dump requires a non-empty directory path".into());
                }
                dump_dir = Some(PathBuf::from(dir));
            }
            "--emit-doc-ir" => {
                let dir = match inline_val {
                    Some(v) => OsString::from(v),
                    None => args
                        .next()
                        .ok_or("--emit-doc-ir requires a directory path")?,
                };
                if dir.is_empty() {
                    return Err("--emit-doc-ir requires a non-empty directory path".into());
                }
                emit_doc_ir = Some(PathBuf::from(dir));
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option: {arg_str}"));
            }
            _ => {
                if input.is_some() {
                    return Err(format!("unexpected extra positional argument: {arg_str}"));
                }
                input = Some(PathBuf::from(raw_arg));
            }
        }
    }

    // `--help` takes precedence over option conflicts and `--version`
    // (`CommandLine.hs:161, 1108-1132`, `R15-G6-P2-9`).
    if show_help {
        println!(
            "felix (felix-verifier 0.3.0)\n\
             Usage: felix <FILE.tex> [OPTIONS]\n\
                    felix preview <FILE.tex> [-o <NEW-FILE|->]\n\
                    felix trial <FILE.tex> --candidate <ID> --snapshot <DIGEST> [OPTIONS]\n\
                    felix index build|refresh|status --root <library>\n\
                    felix search <query> | show <id> | usages <id>\n\n\
             Options:\n\
               --diagnostic-format human|jsonl  Versioned records on stdout (default: human)\n\
               --diagnostic-detail brief|full|off  Proof context (default: brief)\n\
               --suggestions on|off            Suggest edits without applying them (default: on)\n\
               --scanonly                      Scan and resolve source graph only\n\
               --parseonly                     Parse formal blocks and lint notation, without checking proofs\n\
               --store <DIR>                   Override the trusted .cache/store in the working directory\n\
               --store-report                  Report module hits, proof replay and verification times\n\
               --refresh                       Clear an explicitly selected --store before running\n\
               --replay                        Check proofs from source, replay certificates and save repairs\n\
               --fresh                         Reprove from source without cache input and save results\n\
               -j, --jobs <N>                  Module limit (verification: auto, parse only: 1). 0 = auto, 1 = serial\n\
               --module-jobs <N>               Override module checking worker concurrency\n\
               --dump <DIR>                    Dump unresolved TPTP problems to directory\n\
               --emit-doc-ir <DIR>             Export felix-doc-ir-v2 JSON to a new directory\n\
               --licenses                      Print verifier and third-party notices\n\
               --version                       Print version information"
        );
        #[cfg(feature = "guidance")]
        println!("  --model <FILE.json>             Load an optional solver schedule model\n  --model-policy <MODE>           adaptive-budget, expected-cost or wall-time-smith (default: model setting)");
        return Ok(None);
    }

    // Enforce mutual-exclusion and standalone `--version` rules
    // (`CommandLine.hs:1026-1034, 1108-1112, 1151-1196`, `R13-G6-B49`, `R15-G6-P2-9`).
    if replay && (fresh || refresh || dump_dir.is_some()) {
        return Err("--replay cannot be combined with --fresh, --refresh or --dump".into());
    }
    if fresh {
        // Keep the existing precedence. A fresh check never empties a store.
        refresh = false;
    }
    if scan_only && parse_only {
        return Err("--scanonly cannot be combined with --parseonly".into());
    }
    if scan_only
        && (fresh
            || replay
            || refresh
            || store_dir.is_some()
            || jobs_set
            || module_jobs.is_some()
            || dump_dir.is_some()
            || emit_doc_ir.is_some()
            || store_report)
    {
        return Err(
            "--scanonly cannot be combined with verification/store/concurrency options".into(),
        );
    }
    if parse_only
        && (fresh || replay || module_jobs.is_some() || dump_dir.is_some() || store_report)
    {
        return Err(
            "--parseonly cannot be combined with verification-only options (--fresh, --replay, --module-jobs, --dump, --store-report)".into(),
        );
    }
    if show_licenses {
        if raw_arg_count > 1 {
            return Err("--licenses cannot be combined with extra arguments".into());
        }
        println!(
            "{}\n{}",
            include_str!("../../../LICENSE"),
            include_str!("../../../../THIRD_PARTY_NOTICES"),
        );
        return Ok(None);
    }
    if show_version {
        if raw_arg_count > 1 {
            return Err("--version cannot be combined with extra arguments".into());
        }
        println!("felix-verifier 0.3.0");
        return Ok(None);
    }

    let input = input.ok_or("missing input .tex file (use --help for usage)")?;
    #[cfg(feature = "guidance")]
    if model_policy.is_some() && model_path.is_none() {
        return Err("--model-policy requires --model".into());
    }
    #[cfg(feature = "guidance")]
    if model_path.is_some() && (scan_only || parse_only) {
        return Err("--model requires verification".into());
    }
    Ok(Some(CliOptions {
        input,
        #[cfg(feature = "guidance")]
        model: model_path
            .map(|path| {
                felix_guidance::Model::load(&path, model_policy)
                    .map_err(|e| format!("cannot load --model {}: {e}", path.display()))
            })
            .transpose()?,
        output,
        scan_only,
        parse_only,
        store_dir,
        store_report,
        refresh,
        mode: if fresh {
            CacheMode::Fresh
        } else if replay {
            CacheMode::Replay
        } else {
            CacheMode::Normal
        },
        // Standalone parsing and Doc-IR keep the original single worker.
        jobs: if jobs_set || scan_only || parse_only || module_jobs.is_some() {
            jobs
        } else {
            0
        },
        module_jobs,
        dump_dir,
        optional_dumps: Default::default(),
        emit_doc_ir,
    }))
}

pub(crate) fn parse_args() -> Result<Option<CliOptions>, String> {
    let mut args = std::env::args_os().skip(1).peekable();
    let trial = args.peek().is_some_and(|a| a == "trial");
    if trial {
        args.next();
    }
    let Some(mut opts) = parse_args_from(args)? else {
        return Ok(None);
    };
    opts.optional_dumps = proof_dump::OptionalDumps::from_env();
    opts.output.validate(trial, &opts)?;
    Ok(Some(opts))
}
