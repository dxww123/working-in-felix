//! `felix-docgen` command-line interface.
//!
//! Subcommands:
//! - `build --ir <DIR> --out <DIR> [--lexicon <TSV>] [--title <TITLE>] [--chunk-size <N>]`
//! - `serve --dir <DIR> [--bind 127.0.0.1] [--port 8080]`

mod builtins;
mod json;
mod lexicon;
mod prose_math;
mod render;
mod server;
mod site;

use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

const VERSION: &str = env!("CARGO_PKG_VERSION");

fn print_usage() {
    println!(
        "felix-docgen {VERSION}\n\
         Static HTML documentation generator for Felix Semantic IR (felix-doc-ir-v2, with v1 compatibility)\n\n\
         Usage:\n\
           felix-docgen build --ir <DIR> --out <DIR> [OPTIONS]\n\
           felix-docgen serve --dir <DIR> [--bind <ADDR>] [--port <PORT>]\n\n\
         Build options:\n\
           --ir <DIR>           Input Semantic IR directory (from `felix --emit-doc-ir`)\n\
           --out <DIR>          Output directory for the generated static website\n\
           --lexicon <FILE>     Legacy IR only. Ignored when render_templates is present.\n\
           --title <TITLE>      Site title shown in header and homepage (default: Working in Felix)\n\
           --chunk-size <N>     Max declarations per popover JSON chunk (default: 350)\n\n\
         Serve options:\n\
           --dir <DIR>          Generated site directory to serve\n\
           --bind <ADDR>        Bind address (default: 127.0.0.1)\n\
           --port <PORT>        TCP port (default: 8080)\n\n\
         General:\n\
           -h, --help           Show this help message\n\
           --version            Show version"
    );
}

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let Some(first) = args.next() else {
        print_usage();
        return ExitCode::from(2);
    };
    let Some(cmd) = first.to_str() else {
        eprintln!("error: invalid subcommand");
        return ExitCode::from(2);
    };
    match cmd {
        "-h" | "--help" => {
            print_usage();
            ExitCode::SUCCESS
        }
        "--version" => {
            println!("felix-docgen {VERSION}");
            ExitCode::SUCCESS
        }
        "build" => run_build(args),
        "serve" => run_serve(args),
        other => {
            eprintln!("error: unknown subcommand '{other}' (expected 'build' or 'serve')");
            ExitCode::from(2)
        }
    }
}

fn take_val(
    inline: Option<&str>,
    args: &mut impl Iterator<Item = OsString>,
    flag: &str,
) -> Result<OsString, String> {
    if let Some(v) = inline {
        if v.is_empty() {
            return Err(format!("{flag} requires a non-empty value"));
        }
        return Ok(OsString::from(v));
    }
    let next = args
        .next()
        .ok_or_else(|| format!("{flag} requires a value"))?;
    if next.is_empty() {
        return Err(format!("{flag} requires a non-empty value"));
    }
    Ok(next)
}

fn run_build(mut args: impl Iterator<Item = OsString>) -> ExitCode {
    let mut ir_dir: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut lexicon_override: Option<PathBuf> = None;
    let mut title = "Working in Felix".to_string();
    let mut chunk_size = 350usize;

    while let Some(raw) = args.next() {
        let Some(s) = raw.to_str() else {
            eprintln!("error: non-UTF-8 flag");
            return ExitCode::from(2);
        };
        if s == "-h" || s == "--help" {
            print_usage();
            return ExitCode::SUCCESS;
        }
        let (flag, inline) = match s.find('=') {
            Some(eq) if s.starts_with("--") => (&s[..eq], Some(&s[eq + 1..])),
            _ => (s, None),
        };
        let parsed = match flag {
            "--ir" => take_val(inline, &mut args, flag).map(|v| ir_dir = Some(PathBuf::from(v))),
            "--out" => take_val(inline, &mut args, flag).map(|v| out_dir = Some(PathBuf::from(v))),
            "--lexicon" => take_val(inline, &mut args, flag)
                .map(|v| lexicon_override = Some(PathBuf::from(v))),
            "--title" => take_val(inline, &mut args, flag).and_then(|v| {
                v.into_string()
                    .map(|t| title = t)
                    .map_err(|_| "--title must be valid UTF-8".to_string())
            }),
            "--chunk-size" => take_val(inline, &mut args, flag).and_then(|v| {
                let s = v
                    .into_string()
                    .map_err(|_| "--chunk-size must be valid UTF-8".to_string())?;
                chunk_size = s
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --chunk-size: {s}"))?;
                Ok(())
            }),
            other => Err(format!("unknown build option: {other}")),
        };
        if let Err(msg) = parsed {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    }

    let Some(ir_dir) = ir_dir else {
        eprintln!("error: missing required --ir <DIR>");
        return ExitCode::from(2);
    };
    let Some(out_dir) = out_dir else {
        eprintln!("error: missing required --out <DIR>");
        return ExitCode::from(2);
    };

    let start = Instant::now();
    let cfg = site::BuildConfig {
        ir_dir,
        out_dir: out_dir.clone(),
        lexicon_override,
        title,
        chunk_size,
    };
    match site::build_site(&cfg) {
        Ok(summary) => {
            println!(
                "built static site in {:.2}s: {} module(s), {} declaration(s), {} chunk(s), {} lexicon hint(s) [{}] -> {}",
                start.elapsed().as_secs_f64(),
                summary.modules,
                summary.declarations,
                summary.chunks,
                summary.lexicon_entries,
                summary.status.summary(),
                out_dir.display()
            );
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(1)
        }
    }
}

fn run_serve(mut args: impl Iterator<Item = OsString>) -> ExitCode {
    let mut dir: Option<PathBuf> = None;
    let mut bind = "127.0.0.1".to_string();
    let mut port = 8080u16;

    while let Some(raw) = args.next() {
        let Some(s) = raw.to_str() else {
            eprintln!("error: non-UTF-8 flag");
            return ExitCode::from(2);
        };
        if s == "-h" || s == "--help" {
            print_usage();
            return ExitCode::SUCCESS;
        }
        let (flag, inline) = match s.find('=') {
            Some(eq) if s.starts_with("--") => (&s[..eq], Some(&s[eq + 1..])),
            _ => (s, None),
        };
        let parsed = match flag {
            "--dir" => take_val(inline, &mut args, flag).map(|v| dir = Some(PathBuf::from(v))),
            "--bind" => take_val(inline, &mut args, flag).and_then(|v| {
                v.into_string()
                    .map(|b| bind = b)
                    .map_err(|_| "--bind must be valid UTF-8".to_string())
            }),
            "--port" => take_val(inline, &mut args, flag).and_then(|v| {
                let s = v
                    .into_string()
                    .map_err(|_| "--port must be valid UTF-8".to_string())?;
                port = s
                    .parse::<u16>()
                    .map_err(|_| format!("invalid --port: {s}"))?;
                Ok(())
            }),
            other => Err(format!("unknown serve option: {other}")),
        };
        if let Err(msg) = parsed {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    }

    let Some(dir) = dir else {
        eprintln!("error: missing required --dir <DIR>");
        return ExitCode::from(2);
    };
    match server::serve_directory(&dir, &bind, port) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(1)
        }
    }
}
