//! Only names from the failed driver's visible environment may yield edits.
//! The library index supplies prose evidence, never candidate authority.
use super::*;

fn score(wanted: &str, name: &str) -> Option<(usize, &'static str)> {
    if wanted == name || name.len() > 192 || wanted.len() > 192 {
        return None;
    }
    let mut a = wanted.split('_').collect::<Vec<_>>();
    let mut b = name.split('_').collect::<Vec<_>>();
    a.sort_unstable();
    b.sort_unstable();
    if a == b {
        return Some((0, "same words in a different order, visible here"));
    }
    let max = (wanted.len() / 5).clamp(1, 3);
    if wanted.len().abs_diff(name.len()) > max {
        return None;
    }
    let mut row: Vec<usize> = (0..=name.len()).collect();
    for (i, c) in wanted.bytes().enumerate() {
        let mut prev = row[0];
        row[0] = i + 1;
        for (j, d) in name.bytes().enumerate() {
            let cost = (prev + usize::from(c != d)).min(row[j].min(row[j + 1]) + 1);
            prev = row[j + 1];
            row[j + 1] = cost;
        }
        if *row.iter().min()? > max {
            return None;
        }
    }
    (row[name.len()] <= max).then_some((row[name.len()], "similar spelling, visible here"))
}

pub(super) fn generate(
    r: &mut Record,
    path: &Path,
    text: &str,
    span: Option<&source::Span>,
    snapshot: Option<&str>,
) -> Vec<Candidate> {
    let mut edits = vec![];
    let hint=match r.code {
        "SCAN_ERROR" if r.message.contains("unexpected character in formal text: '\\t'")=>"Replace the tab inside formal text with spaces.",
        "UNCLOSED_ENVIRONMENT"=>"Check the opening delimiter and close it before starting the next environment.",
        "PARSE_UNEXPECTED"=>"Check the preceding delimiter and whether the phrase or notation is imported here.",
        "PARSE_AMBIGUOUS"=>"Parenthesize the expression or disambiguate the competing syntax.",
        "UNKNOWN_REFERENCE"=>"Check spelling, import visibility and declaration order at this step.",
        "DUPLICATE_BINDER"=>"Rename one binder and only the occurrences it binds.",
        "UNBOUND_VARIABLE"=>"Introduce the variable or check its enclosing binder.",
        "UNDETERMINED_PARAMETER"=>"Make the undetermined argument explicit in an intermediate assertion.",
        "ANTECEDENT_UNAVAILABLE"=>"Prove the instantiated premise for this match before citing the rule.",
        "NO_MATCHING_CONCLUSION"=>"Compare the target with each cited conclusion and its direction.",
        "STEP_MISMATCH"=>"Compare the next binder or connective with the current goal.",
        "AMBIGUOUS_INDUCTION" => match r.induction.as_ref() {
            Some((
                felix_checking::InductionKind::Transfinite,
                felix_checking::AmbiguousInductionReason::MultipleGuardsOnBinder { guards, .. },
            )) if guards.len() == 1 => "Remove the duplicate hereditary assumption on this variable so only one hereditary guard is active for transfinite induction.",
            Some((
                felix_checking::InductionKind::Transfinite,
                felix_checking::AmbiguousInductionReason::MultipleGuardsOnBinder { .. },
            )) => "Keep only one hereditary guard in scope for this variable (for example via an intermediate claim) so transfinite induction has a unique hereditary premise.",
            Some((felix_checking::InductionKind::Transfinite, _)) => "Isolate the single ordinal binder to induct on (for example via an intermediate claim), or use `Proof by \\in-induction on $...$`.",
            _ => "Write `Proof by \\in-induction on $...$` with one eligible binder.",
        },
        "REFUTATION_SATURATED"=>"The internal search saturated. Check for missing premises or give an intermediate assertion.",
        "INTERNAL_LIMIT"=>"Local inference exhausted its work budget. Split this assertion or narrow its citations.",
        "SOLVER_INCOMPLETE"=>match r.proof.solver.map(|s| s.reason) {
            Some(felix_checking::SolverIncompleteReason::Saturated)=>"Internal search saturated without finding a proof. Check for missing citations, an unfolded definition, or an earlier incorrect step (raising search limits rarely helps).",
            Some(felix_checking::SolverIncompleteReason::Budget | felix_checking::SolverIncompleteReason::ClauseLimit)=>"Internal search reached its work or clause budget. Split this step into smaller intermediate assertions or narrow its citations.",
            Some(felix_checking::SolverIncompleteReason::ReconstructLimit)=>"Internal search found a candidate that exceeded the proof-reconstruction limit. Split this step into smaller lemmas.",
            Some(felix_checking::SolverIncompleteReason::Unsupported)=>"Goal or premises fall outside the built-in solver's active fragment. Unfold or rewrite the step explicitly.",
            Some(felix_checking::SolverIncompleteReason::Disabled)=>"Built-in proof search is disabled (FELIX_INTERNAL_SOLVER=0).",
            None=>"Built-in proof search did not find a proof. Check the goal and citations, or split the step into intermediate assertions.",
        },
        _=>""
    };
    if !hint.is_empty() {
        r.help.push(hint.into());
    }
    let premise = r.proof.unproved_premises.iter().find(|(source, _, term)| {
        r.proof.references.contains(source) && !term.contains('…') && term.len() <= 240
    });
    if let Some((rule, n, term)) = premise {
        r.help.insert(0,format!("Try proving {term} before citing {rule}. Its premise {n} was not established in this match."));
    }
    let Some(span) = span else { return edits };
    if r.code == "PARSE_UNEXPECTED" && text.get(span.range.clone()) == Some("\\end") {
        r.help.insert(
            0,
            "Check for a missing final period immediately before this environment ends.".into(),
        );
    }
    if let Some(missing) = &r.unknown {
        let mut names = r
            .visible
            .iter()
            .filter_map(
                |n| match r.proof.matching_facts.iter().find(|(name, _)| name == n) {
                    Some((_, true)) => Some((0, n, "visible fact has the same elaborated goal")),
                    Some((_, false)) => Some((1, n, "visible fact has the goal as a conjunct")),
                    None => score(missing, n).map(|(s, b)| (s + 2, n, b)),
                },
            )
            .collect::<Vec<_>>();
        names.sort_unstable();
        names.dedup();
        for (_, name, basis) in names.into_iter().take(3) {
            let edit = snapshot
                .and_then(|id| Candidate::new(path, text, span, id, name.clone(), basis.into()));
            if let Some(edit) = edit {
                edits.push(edit);
            } else {
                r.help
                    .push(format!("Consider {name} ({basis}, unverified)."));
            }
        }
    }
    let query = r
        .unknown
        .clone()
        .or_else(|| premise.map(|(_, _, term)| term.clone()))
        .or_else(|| r.proof.goal.clone())
        .or_else(|| {
            if r.phase != "parse" {
                return None;
            }
            text.lines()
                .nth(span.line - 1)
                .map(|line| line.trim().chars().take(160).collect())
        });
    if let Some(query) = query {
        for hit in index::lookup(path, span.line, span.column, &query, 4, &r.proof.bindings) {
            if hit.marker == r.proof.declaration || hit.visibility == "stale" {
                continue;
            }
            let scope = match hit.visibility.as_str() {
                "not_imported" => "check import",
                "later" => "declared later",
                "visible" if r.visible.contains(&hit.marker) => "visible name",
                "visible" => "check applicability",
                _ => hit.visibility.as_str(),
            };
            r.help.push(format!(
                "{} {} in {}:{} [{}, {}, {}, {}] {} — {} (unverified)",
                hit.kind,
                hit.marker,
                hit.module,
                hit.line,
                scope,
                hit.category,
                hit.status,
                hit.basis,
                hit.statement.chars().take(200).collect::<String>(),
                hit.id
            ));
        }
    }
    edits
}
