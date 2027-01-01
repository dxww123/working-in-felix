//! Fast single-module `felix-doc-ir-v2` preview exporter (`felix preview <FILE.tex>`).
//!
//! Strictly presentation-only (never proof authority): resolves the import closure
//! and plans dynamic lexicons so the entry module parses with exact custom notation,
//! without parsing upstream proofs or emitting upstream JSON files.

use super::*;
use std::ffi::OsString;
use std::process::ExitCode;

const HELP: &str = "felix preview <FILE.tex> [-o <FILE|->]
Export single-module felix-doc-ir-v2 JSON for live human preview (never proof authority).

Options:
  -o, --output <FILE|->   Create a new file without overwriting, or '-' for stdout (default)
  -h, --help              Print this help message";

#[derive(Debug, PartialEq, Eq)]
struct PreviewArgs {
    input: PathBuf,
    output: Option<PathBuf>,
}

fn parse_preview_args<I, S>(iter: I) -> Result<Option<PreviewArgs>, String>
where
    I: IntoIterator<Item = S>,
    S: Into<OsString>,
{
    let mut args = iter.into_iter().map(Into::into);
    let mut input: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut show_help = false;
    let mut after_double_dash = false;

    while let Some(raw) = args.next() {
        if after_double_dash {
            if input.is_some() {
                return Err(format!(
                    "unexpected extra positional argument: {}",
                    raw.to_string_lossy()
                ));
            }
            input = Some(PathBuf::from(raw));
            continue;
        }
        let Some(arg_str) = raw.to_str() else {
            if raw.as_encoded_bytes().starts_with(b"-") {
                return Err(format!("unknown option: {}", raw.to_string_lossy()));
            }
            if input.is_some() {
                return Err(format!(
                    "unexpected extra positional argument: {}",
                    raw.to_string_lossy()
                ));
            }
            input = Some(PathBuf::from(raw));
            continue;
        };
        if arg_str == "--" {
            after_double_dash = true;
            continue;
        }
        let (flag, inline_val) = if let Some(eq) = arg_str.find('=') {
            if arg_str.starts_with("--") {
                (&arg_str[..eq], Some(&arg_str[eq + 1..]))
            } else {
                (arg_str, None)
            }
        } else {
            (arg_str, None)
        };
        match flag {
            "-h" | "--help" => {
                if inline_val.is_some() {
                    return Err(format!("option {flag} does not accept a value"));
                }
                show_help = true;
            }
            "-o" | "--output" => {
                if output.is_some() {
                    return Err(format!("duplicate option: {flag}"));
                }
                let dest = match inline_val {
                    Some(v) => OsString::from(v),
                    None => args
                        .next()
                        .ok_or_else(|| format!("{flag} requires an output file path or '-'"))?,
                };
                if dest.is_empty() {
                    return Err(format!("{flag} requires a non-empty output path"));
                }
                output = Some(PathBuf::from(dest));
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option: {arg_str}"));
            }
            _ => {
                if input.is_some() {
                    return Err(format!("unexpected extra positional argument: {arg_str}"));
                }
                input = Some(PathBuf::from(raw));
            }
        }
    }

    if show_help {
        return Ok(None);
    }
    let input = input.ok_or("missing input .tex file (use `felix preview --help` for usage)")?;
    Ok(Some(PreviewArgs { input, output }))
}

/// Build only symbol summaries for imports. The entry is the only module
/// whose proofs and prose can produce rendered items.
fn prepare_preview(input: &Path) -> Result<RenderedModule, ExportError> {
    let graph = resolve_source_graph(input).map_err(|e| ExportError::Problem {
        failure: Failure::graph(&e),
        code: "SOURCE_GRAPH",
        message: crate::format_source_graph_error(&e),
    })?;
    let DocPlan {
        graph_id,
        editor_sources,
        sources,
        mut plans,
    } = DocPlan::new(graph, Scope::Entry)?;
    let entry_plan = plans.pop().expect("planned entry module");
    let mut exports = SymbolExports::new(&sources);
    let mut rules = Vec::new();
    for (index, plan) in plans.into_iter().enumerate() {
        let source = &sources[index];
        let mut syms = exports.imports(source);
        summary::summarize(source, &plan, &mut syms, &mut rules)?;
        exports.retain(index, syms);
    }
    let entry = sources.last().expect("entry source");
    let blocks = crate::diagnostics::parse(&entry_plan)
        .map_err(|err| ExportError::parse(entry_plan.path(), err))?;
    let located = source::locate_blocks(&entry.text, entry_plan.scan(), blocks)?;
    let mut preview = RenderedModule::lower(
        entry,
        entry.import_ids(&sources),
        &entry.text,
        &located,
        &mut exports.imports(entry),
        Some(&graph_id),
    )?;
    preview.editor_sources = editor_sources;
    preview.complete_entry(rules);
    Ok(preview)
}

fn run(args: PreviewArgs) -> Result<(), ExportError> {
    let preview = prepare_preview(&args.input)?;
    match args.output.as_deref() {
        Some(path) if path != Path::new("-") => {
            output::publish_new_file(path, |writer| preview.write_json(writer, None)).map_err(
                |e| {
                    format!(
                        "preview requires a new output file, cannot publish {}: {e}",
                        clean_path_string(path)
                    )
                },
            )?;
        }
        _ => preview
            .write_json(BufWriter::new(io::stdout().lock()), None)
            .map_err(|e| format!("failed to write preview doc-ir: {e}"))?,
    }
    Ok(())
}

pub(crate) fn dispatch() -> Option<ExitCode> {
    let mut args = std::env::args_os().skip(1);
    if args.next()?.to_str() != Some("preview") {
        return None;
    }
    let parsed = match parse_preview_args(args) {
        Ok(None) => {
            println!("{HELP}");
            return Some(ExitCode::SUCCESS);
        }
        Ok(Some(opts)) => opts,
        Err(msg) => {
            diagnostic!("error: {msg}");
            return Some(ExitCode::from(2));
        }
    };

    Some(match run(parsed) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => err.emit(None).exit(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preview_args_parse_stdout_output_and_help() {
        let bare = parse_preview_args(["foo.tex"]).unwrap().unwrap();
        assert_eq!(bare.input, PathBuf::from("foo.tex"));
        assert_eq!(bare.output, None);

        let with_out = parse_preview_args(["foo.tex", "-o", "out.json"])
            .unwrap()
            .unwrap();
        assert_eq!(with_out.input, PathBuf::from("foo.tex"));
        assert_eq!(with_out.output, Some(PathBuf::from("out.json")));

        let inline = parse_preview_args(["--output=-", "foo.tex"])
            .unwrap()
            .unwrap();
        assert_eq!(inline.input, PathBuf::from("foo.tex"));
        assert_eq!(inline.output, Some(PathBuf::from("-")));

        assert_eq!(parse_preview_args(["--help"]).unwrap(), None);
        assert!(parse_preview_args(Vec::<&str>::new()).is_err());
        assert!(parse_preview_args(["a.tex", "b.tex"]).is_err());
        assert!(parse_preview_args(["--unknown", "a.tex"]).is_err());
    }

    #[test]
    fn preview_emits_only_entry_module_with_imported_lexicon_and_unverified_flag() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let root =
            std::env::temp_dir().join(format!("felix-preview-test-{}-{nonce}", std::process::id()));
        fs::create_dir_all(&root).unwrap();

        let dep = root.join("dep.tex");
        let entry = root.join("entry.tex");
        fs::write(
            &dep,
            concat!(
                "\\begin{definition}\\label{dep_rel}\n",
                "    % @render ≐\n",
                "    % @render[relation_neg/0] ≠\n",
                "    $x \\myrel y$ iff $x = y$.\n",
                "\\end{definition}\n",
                "\\begin{definition}\\label{dep_family}\n",
                "    % @render (#3)_{\\row{#2\\in #1}}\n",
                "    $\\Bind{2}{\\familyOn}:\\Set\\to(\\Set\\to\\Set)\\to\\Set\n",
                "        =\\fun{a:\\Set}{\\fun{F:\\Set\\to\\Set}{\\Apply{F}{a}}}$.\n",
                "\\end{definition}\n",
                "\\begin{definition}\\label{dep_product}\n",
                "    % @render (#2,#1)\n",
                "    %! infixl 4\n",
                "    $x\\tensorDemo y=x$.\n",
                "\\end{definition}\n",
                "\\begin{abbreviation}\\label{dep_unit}\n",
                "    % @render 0_{#1}\n",
                "    $\\unitDemo[A]=A$.\n",
                "\\end{abbreviation}\n",
                "\\begin{abbreviation}\\label{dep_action}\n",
                "    % @render #1(#2)\n",
                "    $\\actDemo[A](x)=x$.\n",
                "\\end{abbreviation}\n",
                "\\begin{abbreviation}\\label{dep_pair}\n",
                "    % @render (#3+_{#1}#2)\n",
                "    $\\pairDemo[A](x,y)=x$.\n",
                "\\end{abbreviation}\n",
            ),
        )
        .unwrap();
        fs::write(
            &entry,
            concat!(
                "\\import{dep.tex}\n",
                "\\section{Preview Demo}\n",
                "\\begin{theorem}[Comparison $a\\myrel a$]\\label{entry_thm}\n",
                "    For all $a$ we have $a \\myrel a$.\n",
                "\\end{theorem}\n",
                "\\begin{proof}\n",
                "    Follows by \\obv{dep_rel}.\n",
                "\\end{proof}\n",
            ),
        )
        .unwrap();

        let mut buf = Vec::new();
        let preview = prepare_preview(&entry).expect("preview entry");
        preview.write_json(&mut buf, None).unwrap();
        let _ = fs::remove_dir_all(&root);

        assert_eq!(
            preview
                .items
                .iter()
                .filter(|item| matches!(item, ModuleItemIr::Decl(_)))
                .count(),
            1
        );
        assert_eq!(&preview.templates[7..], &display::primitives(None));
        for (index, name) in ["unitDemo", "actDemo", "pairDemo"].iter().enumerate() {
            let rule = &preview.templates[4 + index];
            assert_eq!(rule.arity, index + 1);
            assert_eq!(rule.indexed.as_deref(), Some(*name));
            assert!(rule.command.is_none() && rule.infix.is_none());
        }
        let infix = &preview.templates[3];
        assert_eq!(infix.marker, "dep_product");
        assert_eq!(infix.infix.as_deref(), Some("tensorDemo"));
        assert_eq!(infix.arity, 2);
        assert_eq!(infix.command, None);
        assert!(preview
            .templates
            .iter()
            .any(|r| r.owner == "builtin" && r.marker == "carrier" && r.arity == 1));
        let binder = &preview.templates[2];
        assert_eq!(binder.command.as_deref(), Some("familyOn"));
        assert_eq!(binder.marker, "dep_family");
        assert_eq!(binder.category, "operator");
        assert_eq!(binder.arity, 3);
        let rule = &preview.templates[0];
        assert_eq!(rule.owner, "dep");
        assert_eq!(rule.command.as_deref(), Some("myrel"));
        assert_eq!(rule.marker, "dep_rel");
        assert_eq!(rule.template, "<mo>≐</mo>");
        assert_eq!(preview.templates[1].category, "relation_neg");
        let json = String::from_utf8(buf).unwrap();
        assert!(json.contains("\"render_templates\":[{\"module\":\"dep\""));
        assert!(json.contains("\"command\":\"myrel\""));
        assert!(json.contains("\"command\":\"familyOn\""));
        assert!(json.contains("\"indexed\":\"pairDemo\""));
        assert!(json.contains("\"infix\":\"tensorDemo\""));
        assert!(json.contains("\"schema\":\"felix-doc-ir-v2\""), "{json}");
        assert!(json.contains("\"id\":\"entry\""), "{json}");
        assert!(json.contains("\"title\":\"Preview Demo\""), "{json}");
        assert!(
            json.contains(r#""title":"Comparison $a\\myrel a$""#),
            "{json}"
        );
        assert!(json.contains("\"verified\":false"), "{json}");
        assert!(json.contains("\"imports\":[\"dep\"]"), "{json}");
        assert!(json.contains("\"id\":\"entry#entry_thm\""), "{json}");
        assert!(
            !json.contains("\"marker\":\"dep_rel\""),
            "dep declaration must not be emitted as entry item: {json}"
        );
    }
}
