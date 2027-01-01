use super::*;

#[test]
fn parses_cli_flags_and_defaults() {
    let opts = parse_args_from([
        "set.tex",
        "--store",
        "/tmp/felix-store",
        "--refresh",
        "-j",
        "3",
    ])
    .unwrap()
    .unwrap();

    assert_eq!(opts.input, PathBuf::from("set.tex"));
    assert_eq!(opts.store_dir, Some(PathBuf::from("/tmp/felix-store")));
    assert!(opts.refresh);
    assert_eq!(opts.mode, CacheMode::Normal);
    assert_eq!(opts.jobs, 3);

    assert!(parse_args_from(["--unknown-flag", "set.tex"]).is_err());
    assert!(parse_args_from(["--fresh"]).is_err());

    let parse_ir = parse_args_from(["--parseonly", "--emit-doc-ir=/tmp/ir", "set.tex"])
        .unwrap()
        .unwrap();
    assert!(parse_ir.parse_only);
    assert_eq!(parse_ir.emit_doc_ir, Some(PathBuf::from("/tmp/ir")));
}

#[test]
fn verification_mode_controls_each_kind_of_cache_access() {
    for (flags, expected, exports, certificates, publish) in [
        (&[][..], CacheMode::Normal, true, true, true),
        (&["--replay"], CacheMode::Replay, false, true, true),
        (&["--fresh"], CacheMode::Fresh, false, false, true),
        (&["--scanonly"], CacheMode::Disabled, false, false, false),
        (&["--parseonly"], CacheMode::Disabled, false, false, false),
        (
            &["--dump", "output"],
            CacheMode::Disabled,
            false,
            false,
            false,
        ),
    ] {
        let opts = parse_args_from(std::iter::once("set.tex").chain(flags.iter().copied()))
            .unwrap()
            .unwrap();
        let mode = opts.cache_mode();
        assert_eq!(mode, expected);
        assert_eq!(mode.reads_exports(), exports);
        assert_eq!(mode.reads_certificates(), certificates);
        assert_eq!(mode.writes(), publish);
    }
}

#[test]
fn parses_flag_aliases_and_rejects_conflicts_and_retired_options() {
    let opts = parse_args_from(["set.tex", "--module-jobs", "4", "--store-report"])
        .unwrap()
        .unwrap();
    assert_eq!(opts.jobs, 1);
    assert_eq!(opts.module_jobs, Some(4));
    assert_eq!(opts.effective_module_jobs(), 4);
    assert!(opts.store_report);

    for (flag, mode) in [
        ("--fresh", CacheMode::Fresh),
        ("--replay", CacheMode::Replay),
    ] {
        let opts = parse_args_from(["set.tex", flag, "--store", "/tmp/s"])
            .unwrap()
            .unwrap();
        assert_eq!(opts.cache_mode(), mode);
        assert_eq!(opts.store_dir, Some(PathBuf::from("/tmp/s")));
    }
    for flag in ["--fresh", "--scanonly", "--parseonly", "--refresh"] {
        assert!(parse_args_from(["set.tex", "--replay", flag]).is_err());
    }
    assert!(parse_args_from(["set.tex", "--replay=on"]).is_err());
    assert!(parse_args_from(["set.tex", "--replay", "--dump", "problems"]).is_err());
    // Haskell `CommandLine.hs:1171-1196`: `--fresh --refresh` succeeds with `refresh` cleared.
    let fr = parse_args_from(["set.tex", "--fresh", "--refresh"])
        .unwrap()
        .unwrap();
    assert!(fr.mode == CacheMode::Fresh && !fr.refresh);
    assert!(parse_args_from(["set.tex", "--scanonly", "--parseonly"]).is_err());

    // Retired external-prover, session, and compatibility flags fail with a migration message.
    for retired in [
        vec!["set.tex", "--prover", "vampire"],
        vec!["set.tex", "--vampire", "vampire"],
        vec!["set.tex", "--prover-arg", "--foo"],
        vec!["set.tex", "--prover-jobs", "2"],
        vec!["set.tex", "--cores", "4"],
        vec!["set.tex", "-t", "5"],
        vec!["set.tex", "-t5"],
        vec!["set.tex", "--timeout", "5"],
        vec!["set.tex", "--timelimit", "5"],
        vec!["set.tex", "--time-limit", "5"],
        vec!["set.tex", "-m", "512"],
        vec!["set.tex", "-m512"],
        vec!["set.tex", "--memory", "512"],
        vec!["set.tex", "--memlimit", "512"],
        vec!["set.tex", "--memory-limit", "512"],
        vec!["set.tex", "--check-render-hints"],
        vec!["set.tex", "--session"],
        vec!["set.tex", "--session-cache-mib=128"],
    ] {
        let err = parse_args_from(retired.iter().copied())
            .expect_err(&format!("retired option must be rejected: {retired:?}"));
        assert!(
            err.contains("has been removed") && err.contains("default"),
            "{retired:?}: {err}"
        );
    }

    // `--help` takes precedence over conflicts and `--version` (`R15-G6-P2-9`).
    assert_eq!(parse_args_from(["--help", "--version"]).unwrap(), None);
    assert_eq!(
        parse_args_from(["--help", "--scanonly", "--parseonly"]).unwrap(),
        None
    );
}

#[test]
fn formats_authorization_summary() {
    let empty = format_authorization_summary(&[]);
    assert_eq!(
        empty,
        "Direct source authorization summary: 0 source axioms, 0 explicit proof gaps.\n"
    );

    let escapes = vec![
        (
            EscapeKind::SourceAxiom,
            Location::new(felix_syntax::SourceDescriptor::new("demo.tex"), 12, 1),
        ),
        (
            EscapeKind::Omitted,
            Location::new(felix_syntax::SourceDescriptor::new("demo.tex"), 25, 5),
        ),
        (
            EscapeKind::Omitted,
            Location::new(felix_syntax::SourceDescriptor::new("demo.tex"), 40, 5),
        ),
    ];
    let summary = format_authorization_summary(&escapes);
    assert!(summary
        .contains("Direct source authorization summary: 1 source axiom, 2 explicit proof gaps."));
    assert!(summary.contains("Source axiom at demo.tex:12:1"));
    assert!(summary.contains("Explicit proof gap at demo.tex:25:5"));
    assert!(summary.contains("Explicit proof gap at demo.tex:40:5"));
}

#[test]
fn aggregate_import_order_does_not_leak_unimported_sibling_facts() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/tmp")
        .join(format!("felix_cli_vis_iso_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let mod_a = dir.join("a.tex");
    let mod_b = dir.join("b.tex");
    let mod_agg = dir.join("agg.tex");

    std::fs::write(
        &mod_a,
        "\\begin{theorem}\\label{thm_from_a}\n  Let $x$ be a set.\n  Then $x = x$.\n\\end{theorem}\n\\begin{proof}\n  Follows.\n\\end{proof}\n",
    )
    .unwrap();
    // `b.tex` does NOT import `a.tex`, yet attempts to cite `thm_from_a`.
    std::fs::write(
        &mod_b,
        "\\begin{theorem}\\label{thm_from_b}\n  Let $x$ be a set.\n  Then $x = x$.\n\\end{theorem}\n\\begin{proof}\n  Follows by \\obv{thm_from_a}.\n\\end{proof}\n",
    )
    .unwrap();
    // `agg.tex` imports `a.tex` first, then `b.tex`.
    std::fs::write(&mod_agg, "\\import{a.tex}\n\\import{b.tex}\n").unwrap();

    let check_graph = |root: &std::path::Path| -> Result<(), felix_checking::CheckingError> {
        let graph = felix_syntax::source_graph::resolve_source_graph_with_root(root, &dir).unwrap();
        let mut module_exported_lexicons: HashMap<PathBuf, Lexicon> = HashMap::new();
        let mut module_indices: HashMap<PathBuf, usize> = HashMap::new();
        let mut module_masks: Vec<Arc<felix_checking::ModuleMask>> = Vec::new();
        let mut parsed = Vec::new();
        for (m_idx, module) in graph.modules.iter().enumerate() {
            let mut lex = Lexicon::builtins();
            let mut mask = felix_checking::ModuleMask::default();
            mask.insert(m_idx as u32);
            for dep in &module.imports {
                let imported = module_exported_lexicons
                    .get(dep)
                    .unwrap_or_else(|| panic!("missing imported lexicon for {}", dep.display()));
                lex.merge_from(imported).unwrap();
                mask.union_with(&module_masks[module_indices[dep]]);
            }
            let mut parser = FelixParser::from_lexicon(&lex);
            let mut blocks = Vec::new();
            for (cidx, chunk) in module.scan.chunks.iter().enumerate() {
                let fix = module.scan.chunk_fixities.get(cidx).copied().flatten();
                if felix_syntax::adapt::adapt_lexicon_for_chunk_with_fixity(&mut lex, chunk, fix)
                    .unwrap()
                {
                    parser = FelixParser::from_lexicon(&lex);
                }
                blocks.push(parser.parse_block(chunk).unwrap());
            }
            module_exported_lexicons.insert(module.canonical_path.clone(), lex);
            module_indices.insert(module.canonical_path.clone(), m_idx);
            module_masks.push(Arc::new(mask));
            parsed.push((m_idx, blocks));
        }
        let mut driver = ModuleDriver::new();
        for (m_idx, blocks) in parsed {
            driver.enter_module_mask(m_idx as u32, Arc::clone(&module_masks[m_idx]))?;
            driver.check_blocks(&blocks, false)?;
        }
        Ok(())
    };

    // Checking `b.tex` standalone fails with UnknownReference("thm_from_a").
    let standalone_err = check_graph(&mod_b).expect_err("standalone b.tex must fail");
    assert!(
        matches!(standalone_err, felix_checking::CheckingError::UnknownReference(ref s) if s == "thm_from_a"),
        "unexpected standalone error: {standalone_err:?}"
    );

    // Checking `agg.tex` (which imports `a` then `b`) must ALSO fail with the exact same error!
    let agg_err =
        check_graph(&mod_agg).expect_err("agg.tex must fail because b.tex does not import a.tex");
    assert!(
        matches!(agg_err, felix_checking::CheckingError::UnknownReference(ref s) if s == "thm_from_a"),
        "unexpected aggregate error: {agg_err:?}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn cli_refresh_validates_input_before_modifying_store_and_rejects_foreign_dir() {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/tmp")
        .join(format!("felix_cli_refresh_guard_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let store_dir = base.join("store");
    let store = ContentAddressedStore::open(&store_dir).unwrap();
    let key = ContentHash::sha256(b"existing-entry");
    store.put("proof", &key, b"keep-me").unwrap();
    drop(store);

    // Missing input file must fail BEFORE store.refresh() runs.
    let missing = base.join("does_not_exist.tex");
    assert!(resolve_source_graph(&missing).is_err());
    let reopened = ContentAddressedStore::open(&store_dir).unwrap();
    assert_eq!(
        reopened.get("proof", &key).unwrap(),
        Some(b"keep-me".to_vec())
    );

    // A non-Felix directory containing unrelated files must be rejected by store open.
    let foreign = base.join("foreign");
    std::fs::create_dir_all(foreign.join("objects")).unwrap();
    std::fs::write(foreign.join("objects").join("other_app.dat"), b"precious").unwrap();
    assert!(ContentAddressedStore::open(&foreign).is_err());
    assert_eq!(
        std::fs::read(foreign.join("objects").join("other_app.dat")).unwrap(),
        b"precious"
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn p2_9_cli_osstring_args_preserve_store_on_parseonly() {
    // P2#9: `OsString` path arguments work directly without forcing UTF-8 on paths.
    let parsed = parse_args_from([
        OsString::from("--store"),
        OsString::from("my_store"),
        OsString::from("--parseonly"),
        OsString::from("sample.tex"),
    ])
    .unwrap()
    .unwrap();
    assert!(parsed.parse_only);
    assert_eq!(parsed.store_dir, Some(PathBuf::from("my_store")));
    assert_eq!(parsed.input, PathBuf::from("sample.tex"));
    // The process-level store assertion runs in tests/module_cache.rs with Cargo's binary.
}

#[test]
fn p3_cli_prelude_path_detection() {
    use std::path::Path;

    assert!(module_pipeline::is_prelude_path(Path::new(
        "library/prelude.tex"
    )));
    assert!(!module_pipeline::is_prelude_path(Path::new(
        "library/not_prelude.tex"
    )));
    #[cfg(windows)]
    {
        assert!(module_pipeline::is_prelude_path(Path::new(
            "library\\Prelude.tex"
        )));
        assert!(module_pipeline::is_prelude_path(Path::new("PRELUDE.TEX")));
    }
}

#[test]
fn r1_group5_cli_empty_paths_jobs_cap_and_sub_prelude_isolation() {
    // 1. G5-4 & G5-9: Reject empty `--store` / `--dump` and excessive `--jobs`.
    for bad_args in [
        vec!["--store", "", "foo.tex"],
        vec!["--dump", "", "foo.tex"],
        vec!["--jobs", "1025", "foo.tex"],
        vec!["--module-jobs", "100000", "foo.tex"],
    ] {
        assert!(
            parse_args_from(bad_args.iter().map(std::ffi::OsString::from)).is_err(),
            "CLI must reject invalid args: {bad_args:?}"
        );
    }
    let ok_opts = parse_args_from(
        [
            "--store", "my_store", "--dump", "my_dump", "--jobs", "1024", "foo.tex",
        ]
        .iter()
        .map(std::ffi::OsString::from),
    )
    .unwrap()
    .unwrap();
    assert_eq!(ok_opts.jobs, 1024);

    // 2. G5-3: Subdirectory `sub/prelude.tex` must NOT be marked as prelude by `prepare_sources`.
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/tmp")
        .join(format!("r1_g5_sub_prelude_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let lib = base.join("library");
    std::fs::create_dir_all(lib.join("sub")).unwrap();
    std::fs::write(lib.join("prelude.tex"), "% root prelude\n").unwrap();
    std::fs::write(lib.join("sub").join("prelude.tex"), "% nested module\n").unwrap();
    std::fs::write(lib.join("root.tex"), "\\import{sub/prelude}\n").unwrap();

    let graph =
        felix_syntax::source_graph::resolve_source_graph_with_root(&lib.join("root.tex"), &lib)
            .expect("graph with sub/prelude.tex must resolve");
    let sources = module_pipeline::prepare_sources(&graph, b"tag");
    let prelude_count = sources.iter().filter(|m| m.prelude).count();
    assert_eq!(
        prelude_count, 1,
        "exactly mount-root prelude.tex is prelude"
    );
    let sub_mod = sources
        .iter()
        .find(|m| {
            m.path
                .ends_with(std::path::Path::new("sub").join("prelude.tex"))
        })
        .expect("sub/prelude.tex must be in graph");
    assert!(
        !sub_mod.prelude,
        "sub/prelude.tex must never inherit prelude foundation privileges"
    );
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn verification_auto_and_explicit_parse_defaults_are_independent() {
    let jobs = |flags: &[&str]| {
        parse_args_from(std::iter::once("input.tex").chain(flags.iter().copied()))
            .unwrap()
            .unwrap()
            .effective_module_jobs()
    };
    for flags in [&[][..], &["--fresh"], &["--replay"], &["--jobs", "0"]] {
        assert_eq!(jobs(flags), 0);
    }
    assert_eq!(jobs(&["--jobs", "1"]), 1);
    assert_eq!(jobs(&["--jobs", "4", "--module-jobs", "0"]), 0);
    assert_eq!(jobs(&["--module-jobs=12", "--jobs", "1"]), 12);
    assert_eq!(jobs(&["--scanonly"]), 1);
    assert_eq!(jobs(&["--parseonly"]), 1);
    assert_eq!(jobs(&["--parseonly", "--emit-doc-ir", "output"]), 1);
    assert_eq!(jobs(&["--parseonly", "--jobs", "0"]), 0);
}

#[test]
fn r12_group6_cli_flags_and_double_dash() {
    let o1 = parse_args_from(["set.tex", "--module-jobs", "2"])
        .unwrap()
        .unwrap();
    assert_eq!(o1.effective_module_jobs(), 2);

    let o2 = parse_args_from(["set.tex", "--module-jobs", "2", "-j", "4"])
        .unwrap()
        .unwrap();
    assert_eq!(o2.effective_module_jobs(), 2);

    // `--flag=value`, glued short option `-j3`, and `--` separator.
    let o3 = parse_args_from(["-j3", "--module-jobs=2", "--", "-leading-dash.tex"])
        .unwrap()
        .unwrap();
    assert_eq!(o3.jobs, 3);
    assert_eq!(o3.effective_module_jobs(), 2);
    assert_eq!(o3.input, PathBuf::from("-leading-dash.tex"));

    // `--help --bogus`, `--version --bogus`, and inline value on boolean flag rejected.
    assert!(parse_args_from(["--help", "--bogus"]).is_err());
    assert!(parse_args_from(["--version", "--bogus"]).is_err());
    assert!(parse_args_from(["--scanonly=1", "set.tex"]).is_err());
}

#[test]
fn r13_group6_cli_regressions() {
    // 1. R13-G6-B49: `--version extra` and `--parseonly` conflict flags rejected,
    //    while `--parseonly -j 4` remains allowed.
    for bad in [
        vec!["--version", "extra"],
        vec!["--version", "--fresh"],
        vec!["--parseonly", "--fresh", "set.tex"],
        vec!["--parseonly", "--dump", "out", "set.tex"],
        vec!["--parseonly", "--store-report", "set.tex"],
    ] {
        assert!(
            parse_args_from(bad.iter().copied()).is_err(),
            "R13-G6-B49: CLI must reject conflicting args {bad:?}"
        );
    }
    let ok_po = parse_args_from(["--parseonly", "-j", "4", "set.tex"])
        .unwrap()
        .unwrap();
    assert!(ok_po.parse_only && ok_po.jobs == 4);

    // 2. R13-G6-B46: `checking_error_is_logical` classifies infrastructure errors as exit 2 (non-logical).
    assert!(!module_pipeline::checking_error_is_logical(
        &felix_checking::CheckingError::ModuleArtifact("corrupt".into())
    ));
    assert!(module_pipeline::checking_error_is_logical(
        &felix_checking::CheckingError::UnknownReference("missing".into())
    ));
}

#[test]
fn r14_cli_scanonly_parseonly_and_workers_regressions() {
    // 1. G6-P3-2 / G5: `--scanonly` rejects verification, store, and concurrency flags.
    for bad in [
        vec!["--scanonly", "-j", "2", "set.tex"],
        vec!["--scanonly", "--module-jobs", "2", "set.tex"],
        vec!["--scanonly", "--store", "s", "set.tex"],
        vec!["--scanonly", "--refresh", "set.tex"],
        vec!["--scanonly", "--fresh", "set.tex"],
        vec!["--scanonly", "--dump", "out", "set.tex"],
        vec!["--scanonly", "--store-report", "set.tex"],
        vec!["--module-jobs", "1025", "set.tex"],
    ] {
        assert!(
            parse_args_from(bad.iter().copied()).is_err(),
            "R14: CLI must reject {bad:?}"
        );
    }
    let ok_so = parse_args_from(["--scanonly", "set.tex"]).unwrap().unwrap();
    assert!(ok_so.scan_only && !ok_so.parse_only);
    assert!(parse_args_from(["--parseonly", "--module-jobs", "2", "set.tex"]).is_err());
    let ok_po = parse_args_from(["--parseonly", "-j", "2", "set.tex"])
        .unwrap()
        .unwrap();
    assert!(ok_po.parse_only && ok_po.jobs == 2);
}

#[test]
fn r16_g5_dump_symlink_prefix_and_overlap_guard() {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/tmp")
        .join(format!("r16_g5_dump_guard_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let store = base.join("store");
    let store_sub = store.join("sub");
    let other = base.join("other");
    let target = base.join("target_dir");
    std::fs::create_dir_all(&store_sub).unwrap();
    std::fs::create_dir_all(&other).unwrap();
    std::fs::create_dir_all(&target).unwrap();

    // 1. G5-P2-2: `validate_dump_dir` rejects trailing `.` and `..` segments unconditionally.
    assert!(
        validate_dump_dir(&base.join("a").join(".."), None).is_err(),
        "R16-G5-P2-2: dump dir ending with `..` must be rejected"
    );
    assert!(
        validate_dump_dir(&base.join("a").join("."), None).is_err(),
        "R16-G5-P2-2: dump dir ending with `.` must be rejected"
    );

    // 2. Try creating a directory link/junction (`symlink_dir` on unix, `mklink /J` on Windows).
    let link_to_store_sub = other.join("link_sub");
    let dump_link = base.join("dump_link");
    let created_links = {
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&store_sub, &link_to_store_sub).is_ok()
                && std::os::unix::fs::symlink(&target, &dump_link).is_ok()
        }
        #[cfg(windows)]
        {
            let mk = |link: &std::path::Path, dst: &std::path::Path| {
                std::process::Command::new("cmd")
                    .args(["/C", "mklink", "/J"])
                    .arg(link)
                    .arg(dst)
                    .output()
                    .map(|o| o.status.success())
                    .unwrap_or(false)
            };
            mk(&link_to_store_sub, &store_sub) && mk(&dump_link, &target)
        }
    };
    if created_links {
        // G5-P2-1: intermediate symlink `<other>/link_sub/../dump` resolves into `<store>/dump`.
        let sneaky_dump = link_to_store_sub.join("..").join("dump");
        let norm_dump = normalize_dir_for_overlap(&sneaky_dump).unwrap();
        let norm_store = normalize_dir_for_overlap(&store).unwrap();
        assert!(
            norm_dump.starts_with(&norm_store) || norm_store.starts_with(&norm_dump),
            "R16-G5-P2-1: symlink-mediated store/dump overlap must be detected: dump={norm_dump:?}, store={norm_store:?}"
        );

        // G5-P2-2: trailing separator, `/.`, and subdirectory under symlinked dump ancestor must be rejected.
        let with_slash = PathBuf::from(format!(
            "{}{}",
            dump_link.display(),
            std::path::MAIN_SEPARATOR
        ));
        assert!(
            validate_dump_dir(&with_slash, None).is_err(),
            "R16-G5-P2-2: trailing-separator symlink dump dir must be rejected"
        );
        assert!(
            validate_dump_dir(&dump_link.join("."), None).is_err(),
            "R16-G5-P2-2: dot-suffixed symlink dump dir must be rejected"
        );
        assert!(
            validate_dump_dir(&dump_link.join("nested"), None).is_err(),
            "R16-G5-P2-2: subdirectory under symlinked dump ancestor must be rejected"
        );
    }

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn r17_g5_dump_drive_relative_dot_and_normalized_path() {
    use std::path::Path;
    // Reject root / drive-relative / dot segments cleanly on all platforms.
    assert!(validate_dump_dir(Path::new("."), None).is_err());
    assert!(validate_dump_dir(Path::new(".."), None).is_err());
    #[cfg(windows)]
    {
        assert!(
            validate_dump_dir(Path::new("C:."), None).is_err(),
            "R17-G5-P3: Windows drive-relative C:. must be rejected"
        );
        assert!(
            validate_dump_dir(Path::new("C:.."), None).is_err(),
            "R17-G5-P3: Windows drive-relative C:.. must be rejected"
        );
        assert!(
            validate_dump_dir(Path::new("C:"), None).is_err(),
            "R17-G5-P3: bare Windows drive prefix C: must be rejected"
        );
        assert!(
            validate_dump_dir(Path::new(r"C:\"), None).is_err(),
            "R17-G5-P3: filesystem root C:\\ must be rejected"
        );
    }
    #[cfg(unix)]
    {
        assert!(validate_dump_dir(Path::new("/"), None).is_err());
    }
}

#[test]
fn r20_g5_dump_nonexistent_parent_traversal_and_overlap() {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/tmp")
        .join(format!("r20_g5_dump_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let nonempty = base.join("nonempty");
    let store = base.join("store");
    std::fs::create_dir_all(&nonempty).unwrap();
    std::fs::create_dir_all(&store).unwrap();
    std::fs::write(nonempty.join("keep.txt"), b"data").unwrap();

    // 1. `<missing>/../nonempty` must be rejected by `validate_dump_dir` (not bypass emptiness)!
    let sneaky_nonempty = base.join("does_not_exist").join("..").join("nonempty");
    assert!(
        validate_dump_dir(&sneaky_nonempty, None).is_err(),
        "R20-G5-P1-1: <nonexistent>/../<nonempty> must be rejected by validate_dump_dir"
    );

    // 2. `<missing>/../store/sub` must be detected as overlapping `--store` by `normalize_dir_for_overlap`!
    let sneaky_store = base
        .join("does_not_exist")
        .join("..")
        .join("store")
        .join("sub");
    let norm_dump = normalize_dir_for_overlap(&sneaky_store).unwrap();
    let norm_store = normalize_dir_for_overlap(&store).unwrap();
    assert!(
        norm_dump.starts_with(&norm_store) || norm_store.starts_with(&norm_dump),
        "R20-G5-P1-1: normalize_dir_for_overlap must resume resolving after <nonexistent>/.. (dump={norm_dump:?}, store={norm_store:?})"
    );
    assert!(
        validate_dump_dir(&sneaky_store, Some(&store)).is_err(),
        "R20-G5-P1-1: validate_dump_dir must reject <nonexistent>/../store/sub"
    );

    let _ = std::fs::remove_dir_all(&base);
}
