use super::*;
use std::cmp::Reverse;

pub(super) struct Catalog {
    pub modules: BTreeMap<String, Module>,
    pub verified: HashMap<String, Observation>,
    pub formal: HashSet<String>,
    pub site: HashSet<String>,
    pub stale: HashSet<String>,
    library: String,
}

pub(super) struct Context {
    pub path: String,
    pub at: Option<(usize, usize)>,
    imports: Option<HashSet<String>>,
}

fn closure(modules: &BTreeMap<String, Module>, start: &str) -> HashSet<String> {
    let mut seen = HashSet::new();
    let mut todo = vec![start];
    while let Some(p) = todo.pop() {
        let Some(m) = modules.get(p) else { continue };
        if seen.insert(m.path.clone()) {
            todo.extend(m.dependencies.iter().map(String::as_str));
        }
    }
    seen
}

impl Catalog {
    pub fn open(root: &Path, check_all: bool) -> Result<Self, String> {
        let records = storage::read::<Vec<Module>>(root, storage::CATALOG).map_err(|e| {
            format!(
                "search index unavailable ({e}), run felix index build --root {}",
                root.display()
            )
        })?;
        let mut catalog = Self::from_modules(root, records);
        if check_all {
            catalog.check_fresh(root);
        }
        Ok(catalog)
    }
    pub fn from_modules(root: &Path, records: Vec<Module>) -> Self {
        let mut modules = records
            .into_iter()
            .map(|m| (m.path.clone(), m))
            .collect::<BTreeMap<_, _>>();
        let mut resolver = resolve::Resolver::new(root);
        let mut aggregate = |name: &str| {
            resolver
                .name(root.join(name))
                .ok()
                .flatten()
                .map(|path| closure(&modules, &path))
                .unwrap_or_default()
        };
        let formal = aggregate("everything.tex");
        let site = aggregate("site.tex");
        let mut verified = HashMap::new();
        if let Ok(history) = storage::read::<Vec<Observation>>(root, storage::HISTORY) {
            for obs in history {
                let Some(module) = modules.get_mut(&obs.path) else {
                    continue;
                };
                if !module.issue.is_empty()
                    || module.snapshot != obs.snapshot
                    || Some(obs.verifier.as_str()) != observed::verifier()
                {
                    continue;
                }
                let existing = module
                    .declarations
                    .iter()
                    .map(|d| d.marker.as_str())
                    .collect::<HashSet<_>>();
                let mut derived = Vec::new();
                for f in &obs.facts {
                    if !existing.contains(f.marker.as_str()) {
                        derived.push(Declaration {
                            marker: f.marker.clone(),
                            kind: "derived".into(),
                            shape: f.shape.clone(),
                            statement: format!("Derived fact: {}", f.shape),
                            ..Default::default()
                        });
                    }
                }
                module.declarations.extend(derived);
                verified.insert(obs.path.clone(), obs);
            }
        }
        Self {
            modules,
            verified,
            formal,
            site,
            stale: HashSet::new(),
            library: storage::hash(root.as_os_str().as_encoded_bytes()),
        }
    }

    /// Explicit search checks all *indexed* files. Failure diagnostics use a
    /// bounded provider check and never trigger a global scan or refresh.
    fn check_fresh(&mut self, root: &Path) {
        let mut resolver = resolve::Resolver::new(root);
        let mut consumers = HashMap::<&str, Vec<&str>>::new();
        let mut todo = Vec::new();
        for m in self.modules.values() {
            for dep in &m.dependencies {
                consumers.entry(dep).or_default().push(&m.path);
            }
            let result = resolver.resolve(&m.path, &m.imports, |p| self.modules.contains_key(p));
            if !resolver.unchanged(m)
                || result.needs_refresh
                || result.paths != m.dependencies
                || (m.issue.is_empty() && !result.issue.is_empty())
            {
                todo.push(m.path.as_str());
            }
        }
        while let Some(name) = todo.pop() {
            if self.stale.insert(name.to_string()) {
                if let Some(more) = consumers.get(name) {
                    todo.extend(more);
                }
            }
        }
    }
    pub fn context(&self, root: &Path, path: String, at: Option<(usize, usize)>) -> Context {
        let current = self.modules.get(&path);
        let mut resolver = resolve::Resolver::new(root);
        let imports = if current.is_some_and(|m| m.issue.is_empty() && resolver.unchanged(m)) {
            Some(closure(&self.modules, &path))
        } else {
            // A new or actively edited proof need not have a catalog row.
            build::read_source(&root.join(&path)).ok().and_then(|text| {
                let scan = felix_syntax::scan_complete_verification_text(
                    felix_syntax::SourceDescriptor::new(path.as_str()),
                    &text,
                )
                .ok()?;
                let raw = scan
                    .imports
                    .into_iter()
                    .map(|i| i.value)
                    .collect::<Vec<_>>();
                let resolution = resolver.resolve(&path, &raw, |d| self.modules.contains_key(d));
                if !resolution.issue.is_empty() {
                    return None;
                }
                let mut result = HashSet::new();
                for dep in resolution.paths {
                    result.extend(closure(&self.modules, &dep));
                }
                Some(result)
            })
        };
        Context { path, at, imports }
    }
    pub fn status(&self, m: &Module) -> &'static str {
        if self.stale.contains(&m.path) {
            "stale"
        } else if !m.issue.is_empty() {
            "failed"
        } else if self.verified.contains_key(&m.path) {
            "verified"
        } else {
            "parsed"
        }
    }
    pub fn category(&self, m: &Module) -> &'static str {
        if m.path.starts_with("papers/") {
            "paper"
        } else if self.formal.contains(&m.path) {
            "formal"
        } else {
            "development"
        }
    }
    pub fn visibility(&self, m: &Module, d: &Declaration, c: Option<&Context>) -> &'static str {
        if self.stale.contains(&m.path) {
            return "stale";
        }
        let Some(c) = c else { return "unknown" };
        if !m.issue.is_empty() || self.stale.contains(&c.path) {
            return "unknown";
        }
        if c.path == m.path {
            let Some(pos) = c.at else { return "unknown" };
            if d.line == 0 {
                return "unknown";
            }
            if pos < (d.through_line, d.through_column) {
                return "later";
            }
        } else {
            let Some(imports) = &c.imports else {
                return "unknown";
            };
            if !imports.contains(&m.path) {
                return "not_imported";
            }
        }
        if matches!(d.kind.as_str(), "abbreviation" | "signature" | "instance")
            || d.marker.starts_with('@')
        {
            return "lexical_only";
        }
        if self
            .verified
            .get(&m.path)
            .is_some_and(|o| !o.facts.is_empty() && !o.facts.iter().any(|f| f.marker == d.marker))
        {
            return "lexical_only";
        }
        "visible"
    }
    pub fn id(&self, m: &Module, index: usize) -> String {
        let prefix = storage::hash(format!("{}:{}", self.library, m.snapshot));
        format!("{}-{index}", &prefix[..24])
    }

    pub fn find(&self, id: &str) -> Result<(&Module, usize), String> {
        let (_, n) = id
            .rsplit_once('-')
            .ok_or("expected a declaration id from felix search")?;
        let n = n.parse::<usize>().map_err(|_| "invalid declaration id")?;
        self.modules
            .values()
            .find(|m| n < m.declarations.len() && self.id(m, n) == id)
            .map(|m| (m, n))
            .ok_or_else(|| "unknown or superseded declaration id".into())
    }

    pub fn usages(&self, m: &Module, d: &Declaration, limit: usize) -> Vec<(&Module, &Usage)> {
        let providers = self
            .modules
            .values()
            .filter(|module| module.declarations.iter().any(|a| a.marker == d.marker))
            .map(|module| module.path.as_str())
            .collect::<Vec<_>>();
        let mut found = Vec::new();
        for user in self.modules.values() {
            if !user.issue.is_empty() || self.stale.contains(&user.path) {
                continue;
            }
            let mut usages = user
                .usages
                .iter()
                .filter(|u| u.marker == d.marker)
                .peekable();
            if usages.peek().is_none() {
                continue;
            }
            let visible = closure(&self.modules, &user.path);
            if !visible.contains(&m.path)
                || providers.iter().filter(|p| visible.contains(**p)).count() != 1
            {
                continue;
            }
            for u in usages {
                if user.path == m.path && (u.line, u.column) < (d.through_line, d.through_column) {
                    continue;
                }
                found.push((user, u));
                if found.len() >= limit {
                    return found;
                }
            }
        }
        found
    }

    pub fn search(
        &self,
        query: &str,
        kind: Option<&str>,
        context: Option<&Context>,
        limit: usize,
    ) -> Vec<(&Module, usize, &'static str)> {
        self.ranked(&Query::new(query, &[]), kind, context, limit)
    }

    fn ranked(
        &self,
        q: &Query,
        kind: Option<&str>,
        context: Option<&Context>,
        limit: usize,
    ) -> Vec<(&Module, usize, &'static str)> {
        let mut hits = Vec::new();
        for module in self.modules.values() {
            for (i, d) in module.declarations.iter().enumerate() {
                if kind.is_some_and(|k| match k {
                    "notation" => d.notation.is_empty(),
                    "claim" => !matches!(
                        d.kind.as_str(),
                        "theorem"
                            | "proposition"
                            | "lemma"
                            | "corollary"
                            | "claim"
                            | "classification"
                    ),
                    _ => d.kind != k,
                }) {
                    continue;
                }
                let Some((score, basis)) = q.score(d) else {
                    continue;
                };
                let visibility = self.visibility(module, d, context);
                let scope = match visibility {
                    "visible" => 4,
                    "lexical_only" => 3,
                    "not_imported" | "unknown" => 2,
                    "later" => 1,
                    _ => 0,
                };
                let origin = match self.category(module) {
                    "formal" => 2,
                    "paper" => 1,
                    _ => 0,
                };
                let verified = self.status(module) == "verified";
                let key = (
                    module.issue.is_empty() && visibility != "stale",
                    score == 100,
                    scope,
                    score,
                    origin,
                    verified,
                    Reverse(d.premises.len()),
                    Reverse(d.marker.len()),
                );
                hits.push((Reverse(key), module, i, basis));
            }
        }
        hits.sort_by_key(|h| h.0);
        hits.into_iter()
            .take(limit)
            .map(|(_, m, i, b)| (m, i, b))
            .collect()
    }
}

struct Query {
    raw: String,
    terms: Vec<String>,
    goal: bool,
    alias_heads: Vec<String>,
}
impl Query {
    fn new(raw: &str, bindings: &[String]) -> Self {
        // Look for intermediate lemmas about the expression denoted by a
        // goal variable. Match only active Let aliases supplied by checking.
        let mut alias_heads: Vec<_> = bindings
            .iter()
            .filter_map(|binding| {
                let (name, expr) = binding.split_once(" = ")?;
                let order = raw
                    .split(|c: char| !c.is_alphanumeric() && c != '_')
                    .position(|v| v == name)?;
                let head = expr
                    .trim_start_matches('\\')
                    .split(['(', '{', '[', ' ', ':'])
                    .next()?;
                let head = head.replace('_', "").to_lowercase();
                (head.len() >= 5 && head.len() <= 128 && head.chars().all(char::is_alphanumeric))
                    .then_some((order, head))
            })
            .take(4)
            .collect();
        // The subject of a goal such as P ∈ funs(A,ℝ) is usually much
        // more informative than a common expression such as A = carrier(M).
        alias_heads.sort_unstable();
        let alias_heads = alias_heads.into_iter().map(|(_, head)| head).collect();
        let raw = raw.trim().to_lowercase().replace('ℝ', "reals");
        let goal = raw.contains(['∈', '=', '∀', '∃', '→', '⊆', '∧', '(']) || raw.contains("\\in");
        let terms = raw
            .split(|c: char| !c.is_alphanumeric())
            .filter(|s| {
                !s.is_empty()
                    && (!goal
                        || s.chars().count() > 1
                            && !matches!(*s, "in" | "is" | "the" | "and" | "forall"))
            })
            .take(16)
            .map(str::to_owned)
            .collect();
        Self {
            raw,
            terms,
            goal,
            alias_heads,
        }
    }

    fn score(&self, d: &Declaration) -> Option<(u8, &'static str)> {
        if self.raw.is_empty() {
            return None;
        }
        if d.marker.eq_ignore_ascii_case(&self.raw) {
            return Some((100, "exact name"));
        }
        if !self.alias_heads.is_empty()
            && matches!(
                d.kind.as_str(),
                "theorem" | "lemma" | "proposition" | "corollary" | "claim"
            )
        {
            let best = d
                .conclusion
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .filter(|word| word.len() >= 5)
                .filter_map(|word| {
                    let needle = word.replace('_', "").to_lowercase();
                    self.alias_heads.iter().position(|head| *head == needle)
                })
                .min();
            if let Some(position) = best {
                return Some((
                    98 - position as u8,
                    "goal variable's definition occurs in this conclusion",
                ));
            }
        }
        let marker = d.marker.to_lowercase();
        if marker.contains(&self.raw) {
            return Some((91, "name substring"));
        }
        let contains = |text: &str| {
            !self.terms.is_empty() && self.terms.iter().all(|word| text.contains(word))
        };
        if contains(&marker) {
            return Some(
                if self.raw.contains('_') && self.raw.len() == marker.len() {
                    (96, "same name terms")
                } else {
                    (87, "name terms")
                },
            );
        }
        if d.notation.iter().any(|n| {
            let n = n.to_lowercase();
            let prefix = n.split('_').next().unwrap_or_default().trim();
            n.contains(&self.raw)
                || contains(&n)
                || (self.raw.contains('$')
                    && prefix.len() >= 5
                    && prefix.contains(' ')
                    && self.raw.contains(prefix))
        }) {
            return Some((95, "introduced notation"));
        }
        if self.raw.contains('_') && near(&self.raw, &marker) {
            return Some((90, "similar spelling"));
        }
        let result = d.conclusion.to_lowercase();
        if self.goal && contains(&result) {
            return Some((94, "goal symbols in conclusion"));
        }
        if self.raw.len() >= 2 && result.contains(&self.raw) {
            return Some((85, "conclusion phrase"));
        }
        if contains(&result) {
            return Some((79, "conclusion terms"));
        }
        let statement = d.statement.to_lowercase();
        if self.raw.len() >= 2 && statement.contains(&self.raw) {
            return Some((70, "statement phrase"));
        }
        if contains(&statement) {
            return Some((60, "statement terms"));
        }
        None
    }
}

fn near(left: &str, right: &str) -> bool {
    if left.len() > 128
        || left.len().abs_diff(right.len()) > 2
        || !left.is_ascii()
        || !right.is_ascii()
    {
        return false;
    }
    let mut row: Vec<usize> = (0..=right.len()).collect();
    for (i, a) in left.bytes().enumerate() {
        let mut prev = row[0];
        row[0] = i + 1;
        for (j, b) in right.bytes().enumerate() {
            let old = row[j + 1];
            row[j + 1] = (prev + usize::from(a != b)).min(row[j].min(old) + 1);
            prev = old;
        }
        if row.iter().all(|&x| x > 2) {
            return false;
        }
    }
    row[right.len()] <= 2
}

pub(crate) fn lookup(
    path: &Path,
    line: usize,
    column: usize,
    query: &str,
    limit: usize,
    bindings: &[String],
) -> Vec<Hit> {
    let Some(root) = storage::library_of(path) else {
        return Vec::new();
    };
    let Ok(catalog) = Catalog::open(&root, false) else {
        return Vec::new();
    };
    let Some(name) = path
        .canonicalize()
        .ok()
        .and_then(|p| storage::relative(&root, &p))
    else {
        return Vec::new();
    };
    let context = catalog.context(&root, name, Some((line, column)));
    let mut resolver = resolve::Resolver::new(&root);
    let hits = catalog.ranked(
        &Query::new(query, bindings),
        None,
        Some(&context),
        limit.clamp(1, 16) * 2,
    );
    hits.into_iter()
        .filter_map(|(m, i, basis)| {
            let d = &m.declarations[i];
            if !m.issue.is_empty() || !resolver.unchanged(m) {
                return None;
            }
            Some(Hit {
                marker: d.marker.clone(),
                kind: d.kind.clone(),
                module: m.path.clone(),
                line: d.line,
                category: catalog.category(m).into(),
                status: format!("indexed_{}", catalog.status(m)),
                visibility: catalog.visibility(m, d, Some(&context)).into(),
                basis: basis.into(),
                statement: d.statement.clone(),
                id: catalog.id(m, i),
            })
        })
        .take(limit)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_goal_aliases_can_suggest_a_bridge_lemma() {
        let lemma=Declaration{
            marker:"real_distribution_partial_is_distribution".into(),
            kind:"theorem".into(),
            conclusion:r"Then $\RealDistributionPartial{I}{U}{T}{i}$ is a real distribution on $U$ in coordinates $I$.".into(),
            ..Declaration::default()
        };
        let binding = "P = real_distribution_partial(I, U, T, i) : Set".to_string();
        let goal = "P ∈ funs(A, ℝ)";
        assert_eq!(Query::new(goal, &[]).score(&lemma), None);
        assert_eq!(
            Query::new("Q ∈ funs(A, ℝ)", std::slice::from_ref(&binding)).score(&lemma),
            None
        );
        assert_eq!(Query::new(goal, &[binding]).score(&lemma).unwrap().0, 98);
    }

    #[test]
    fn a_mixed_math_sentence_can_locate_the_missing_phrase() {
        let provider = Declaration {
            notation: vec!["is smooth from _ with norm _ to _ with norm _".into()],
            ..Declaration::default()
        };
        let q = Query::new(
            "Suppose $f$ is smooth from $M$ with norm $p$ to $N$ with norm $q$.",
            &[],
        );
        assert_eq!(q.score(&provider), Some((95, "introduced notation")));
    }
}
