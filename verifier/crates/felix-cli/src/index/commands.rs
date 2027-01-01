use super::*;
use crate::diagnostics::{object, q, strings};
use crate::terminal::Text;
use query::Catalog;

const HELP: &str = "felix index build|refresh|status [--root library] [--jobs N] [--list]
felix search QUERY [--kind KIND] [--from MODULE [--at LINE,COLUMN]]
felix show ID | felix usages ID
All queries accept --root DIR, --limit N, --jsonl (or --diagnostic-format jsonl).
Theorem-family search uses --kind claim. Use --kind notation for syntax.
Search results are evidence from an index snapshot, never proof authority.";

struct Options {
    op: String,
    value: String,
    root: PathBuf,
    kind: Option<String>,
    from: Option<PathBuf>,
    at: Option<(usize, usize)>,
    limit: usize,
    jobs: usize,
    json: bool,
    list: bool,
}

fn number(raw: &str, max: usize) -> Result<usize, String> {
    raw.parse::<usize>()
        .ok()
        .filter(|&n| n != 0 && n <= max)
        .ok_or_else(|| format!("expected an integer from 1 to {max}"))
}

impl Options {
    fn parse(op: String, args: &[String]) -> Result<Self, String> {
        let mut opts = Self {
            op,
            value: String::new(),
            root: if Path::new("library").is_dir() {
                "library".into()
            } else {
                ".".into()
            },
            kind: None,
            from: None,
            at: None,
            limit: 10,
            jobs: std::thread::available_parallelism().map_or(1, |n| n.get().min(6)),
            json: false,
            list: false,
        };
        let mut args = args.iter();
        while let Some(a) = args.next() {
            let mut val = || args.next().ok_or_else(|| format!("missing value for {a}"));
            match a.as_str() {
                "--root" => opts.root = val()?.into(),
                "--kind" if opts.op == "search" => opts.kind = Some(val()?.clone()),
                "--from" if opts.op == "search" || opts.op == "show" => {
                    opts.from = Some(val()?.into())
                }
                "--at" if opts.op == "search" || opts.op == "show" => {
                    let (line, col) = val()?.split_once(',').ok_or("use --at LINE,COLUMN")?;
                    opts.at = Some((number(line, usize::MAX)?, number(col, usize::MAX)?));
                }
                "--limit" if opts.op == "search" || opts.op == "usages" => {
                    opts.limit = number(val()?, 100)?
                }
                "--jobs" | "-j" if opts.op == "index" => opts.jobs = number(val()?, 32)?,
                "--list" if opts.op == "index" => opts.list = true,
                "--jsonl" | "--diagnostic-format=jsonl" => opts.json = true,
                "--diagnostic-format" => match val()?.as_str() {
                    "jsonl" => opts.json = true,
                    "human" | "text" => opts.json = false,
                    _ => return Err("expected text or jsonl".into()),
                },
                "--" if opts.value.is_empty() => opts.value = val()?.clone(),
                _ if !a.starts_with('-') && opts.value.is_empty() => opts.value = a.clone(),
                _ => return Err(format!("unexpected argument {a}")),
            }
        }
        if opts.value.trim().is_empty() || opts.value.len() > 4096 {
            return Err("expected one non-empty argument up to 4096 bytes".into());
        }
        if opts.at.is_some() && opts.from.is_none() {
            return Err("--at requires --from".into());
        }
        opts.root = opts.root.canonicalize().map_err(|e| e.to_string())?;
        if !opts.root.is_dir() {
            return Err("index root must be a directory".into());
        }
        Ok(opts)
    }
    fn output(&self, kind: &str, fields: &[(&str, String)]) {
        let mut row = vec![
            ("schema", q("felix-search-v1")),
            ("operation", q(&self.op)),
            ("record", q(kind)),
        ];
        row.extend_from_slice(fields);
        println!("{}", object(&row));
    }
    fn summary(&self, catalog: &Catalog, reused: Option<usize>, returned: usize, truncated: bool) {
        let modules = catalog.modules.values();
        let failed = modules.clone().filter(|m| !m.issue.is_empty()).count();
        let declarations = modules.clone().map(|m| m.declarations.len()).sum::<usize>();
        let verified = modules
            .clone()
            .filter(|m| catalog.status(m) == "verified")
            .count();
        if self.json {
            self.output(
                "complete",
                &[
                    (
                        "action",
                        q(if self.op == "index" {
                            &self.value
                        } else {
                            &self.op
                        }),
                    ),
                    ("modules", modules.len().to_string()),
                    ("declarations", declarations.to_string()),
                    ("failed", failed.to_string()),
                    ("verified", verified.to_string()),
                    ("stale", catalog.stale.len().to_string()),
                    ("returned", returned.to_string()),
                    ("truncated", truncated.to_string()),
                    ("reused", reused.map_or("null".into(), |n| n.to_string())),
                    ("scope", q("indexed_files")),
                    ("authority", q("none")),
                ],
            );
        } else {
            if truncated {
                println!("Additional matches omitted. Use --limit to expand the list.");
            }
            println!("{} indexed modules, {declarations} declarations, {verified} verified snapshots, {failed} issues, {} stale{}",
                modules.len(),catalog.stale.len(),reused.map_or_else(String::new,|n|format!(", {n} reused")));
        }
    }
    fn inventory(&self, catalog: &Catalog, reused: Option<usize>) {
        let mut rows = 0;
        let resolver = resolve::Resolver::new(&self.root);
        for m in catalog.modules.values() {
            if !self.list && m.issue.is_empty() && !catalog.stale.contains(&m.path) {
                continue;
            }
            let mut roles = Vec::new();
            if resolver.prelude() == Some(m.path.as_str()) {
                roles.push("prelude".to_string());
            }
            if m.declarations.is_empty() && !m.imports.is_empty() {
                roles.push("aggregate".to_string());
            }
            if m.path
                .rsplit('/')
                .next()
                .is_some_and(|f| f.starts_with("_verify_"))
            {
                roles.push("temporary".to_string());
            }
            let status = catalog.status(m);
            if self.json {
                self.output(
                    "module",
                    &[
                        ("module", q(&m.path)),
                        ("category", q(catalog.category(m))),
                        ("roles", strings(&roles)),
                        ("formal", catalog.formal.contains(&m.path).to_string()),
                        ("site", catalog.site.contains(&m.path).to_string()),
                        ("status", q(status)),
                        ("issue", q(&m.issue)),
                        ("snapshot", q(&m.snapshot)),
                        ("declarations", m.declarations.len().to_string()),
                        ("imports", strings(&m.dependencies)),
                        (
                            "axioms",
                            m.declarations
                                .iter()
                                .filter(|d| d.kind == "axiom")
                                .count()
                                .to_string(),
                        ),
                        (
                            "omitted",
                            m.declarations
                                .iter()
                                .filter(|d| d.omitted != 0)
                                .count()
                                .to_string(),
                        ),
                    ],
                );
            } else {
                println!(
                    "{} [{} {}] {} {}",
                    Text(&m.path),
                    catalog.category(m),
                    status,
                    roles.join(" "),
                    Text(&m.issue)
                );
            }
            rows += 1;
        }
        self.summary(catalog, reused, rows, false);
    }

    fn declaration(
        &self,
        catalog: &Catalog,
        module: &Module,
        i: usize,
        basis: &str,
        context: Option<&query::Context>,
    ) {
        let d = &module.declarations[i];
        let id = catalog.id(module, i);
        let scope = catalog.visibility(module, d, context);
        let status = catalog.status(module);
        let observation = catalog
            .verified
            .get(&module.path)
            .filter(|_| status == "verified");
        let shape = observation.and_then(|o| o.facts.iter().find(|fact| fact.marker == d.marker));
        if self.json {
            let mut fields = vec![
                ("id", q(&id)),
                ("marker", q(&d.marker)),
                ("kind", q(&d.kind)),
                ("module", q(&module.path)),
                ("category", q(catalog.category(module))),
                ("status", q(status)),
                ("visibility", q(scope)),
                ("formal", catalog.formal.contains(&module.path).to_string()),
                ("site", catalog.site.contains(&module.path).to_string()),
                ("line", position(d.line)),
                ("column", position(d.column)),
                ("basis", q(basis)),
                ("snapshot", q(&module.snapshot)),
                ("omitted", (d.omitted != 0).to_string()),
                ("notation", strings(&d.notation)),
                ("shape", q(&d.shape)),
                ("conclusion", q(&d.conclusion)),
                (
                    "checked_shape",
                    shape.map_or("null".into(), |f| q(&f.shape)),
                ),
            ];
            if self.op == "show" {
                fields.extend([
                    ("source_sha256", q(&module.source)),
                    ("statement", q(&d.statement)),
                    ("premises", strings(&d.premises)),
                    ("variable_names", strings(&d.parameters)),
                    ("issue", q(&module.issue)),
                    (
                        "provider_import",
                        q(&format!("\\import{{{}}}", module.path)),
                    ),
                    (
                        "verifier",
                        observation.map_or("null".into(), |o| q(&o.verifier)),
                    ),
                    (
                        "prover",
                        observation.map_or("null".into(), |o| q(&o.prover)),
                    ),
                ]);
            }
            self.output("declaration", &fields);
        } else {
            let loc = if d.line == 0 {
                String::new()
            } else {
                format!(":{}:{}", d.line, d.column)
            };
            println!(
                "{id}  {} {}  {}{} [{} {status} {scope}] {basis}",
                Text(&d.kind),
                Text(&d.marker),
                Text(&module.path),
                loc,
                catalog.category(module)
            );
            if !d.notation.is_empty() {
                println!("  syntax  {}", Text(d.notation.join(" | ")));
            }
            if self.op == "show" {
                for line in d.statement.lines() {
                    println!("  {}", Text(line));
                }
                if let Some(f) = shape {
                    println!("  checked  {}", Text(&f.shape));
                }
                if scope == "not_imported" {
                    println!("  provider  \\import{{{}}}", Text(&module.path));
                }
            } else if !d.conclusion.is_empty() {
                let preview = d
                    .conclusion
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ");
                println!("  {}", Text(preview.chars().take(200).collect::<String>()));
            }
        }
    }
    fn run(&self) -> Result<(), String> {
        if self.op == "index" {
            match self.value.as_str() {
                "build" | "refresh" => {
                    let (records, reused) =
                        build::build(&self.root, self.value == "refresh", self.jobs)?;
                    self.inventory(&Catalog::from_modules(&self.root, records), Some(reused));
                }
                "status" => self.inventory(&Catalog::open(&self.root, true)?, None),
                _ => return Err("index expects build, refresh or status".into()),
            }
            return Ok(());
        }
        let catalog = Catalog::open(&self.root, true)?;
        let context = if let Some(path) = &self.from {
            let full = self
                .root
                .join(path)
                .canonicalize()
                .or_else(|_| path.canonicalize())
                .map_err(|e| e.to_string())?;
            let name =
                storage::relative(&self.root, &full).ok_or("--from must point inside --root")?;
            Some(catalog.context(&self.root, name, self.at))
        } else {
            None
        };
        let count = if self.op == "search" {
            let hits = catalog.search(
                &self.value,
                self.kind.as_deref(),
                context.as_ref(),
                self.limit + 1,
            );
            for &(m, i, basis) in hits.iter().take(self.limit) {
                self.declaration(&catalog, m, i, basis, context.as_ref());
            }
            hits.len()
        } else {
            let (m, i) = catalog.find(&self.value)?;
            if self.op == "show" {
                self.declaration(&catalog, m, i, "selected id", context.as_ref());
                1
            } else {
                if catalog.stale.contains(&m.path) || !m.issue.is_empty() {
                    return Err("refresh the declaration before finding usages".into());
                }
                let found = catalog.usages(m, &m.declarations[i], self.limit + 1);
                for (user, u) in found.iter().take(self.limit) {
                    if self.json {
                        self.output(
                            "usage",
                            &[
                                ("id", q(&self.value)),
                                ("module", q(&user.path)),
                                ("owner", q(&u.owner)),
                                ("command", q(&u.command)),
                                ("line", u.line.to_string()),
                                ("column", u.column.to_string()),
                                ("status", q(catalog.status(user))),
                                ("category", q(catalog.category(user))),
                            ],
                        );
                    } else {
                        println!(
                            "{}:{}:{} {} \\{} [{}]",
                            Text(&user.path),
                            u.line,
                            u.column,
                            Text(&u.owner),
                            Text(&u.command),
                            catalog.status(user)
                        );
                    }
                }
                found.len()
            }
        };
        self.summary(&catalog, None, count.min(self.limit), count > self.limit);
        Ok(())
    }
}
fn position(n: usize) -> String {
    if n == 0 {
        "null".into()
    } else {
        n.to_string()
    }
}

pub(crate) fn dispatch() -> Option<ExitCode> {
    let mut args = std::env::args_os().skip(1);
    let op = args.next()?.into_string().ok()?;
    if !matches!(op.as_str(), "index" | "search" | "show" | "usages") {
        return None;
    }
    let args = args
        .map(|arg| arg.into_string())
        .collect::<Result<Vec<_>, _>>();
    let Ok(args) = args else {
        diagnostic!("invalid UTF-8 in query argument");
        return Some(ExitCode::from(2));
    };
    if args
        .first()
        .is_some_and(|arg| arg == "--help" || arg == "-h")
    {
        println!("{HELP}");
        return Some(ExitCode::SUCCESS);
    }
    let result = Options::parse(op.clone(), &args).and_then(|opts| opts.run());
    Some(match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            if args
                .iter()
                .any(|s| s == "--jsonl" || s == "--diagnostic-format=jsonl")
                || args
                    .windows(2)
                    .any(|w| w == ["--diagnostic-format", "jsonl"])
            {
                println!(
                    "{}",
                    object(&[
                        ("schema", q("felix-search-v1")),
                        ("operation", q(&op)),
                        ("record", q("error")),
                        ("message", q(&message))
                    ])
                );
            } else {
                diagnostic!("error: {message}");
            }
            ExitCode::from(2)
        }
    })
}
