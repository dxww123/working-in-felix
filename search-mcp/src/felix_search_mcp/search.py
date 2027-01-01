"""Hybrid exact/FTS retrieval and explainable ranking, separated from MCP transport."""

from __future__ import annotations

import math
import os
import re
import sqlite3
import time

from .models import IndexStats, SearchContext
from .parser import PROOF_KINDS
from .store import IndexStore
from .text import (
    Terminology,
    command_base,
    compact,
    fts_query,
    normalize_lookup,
    tokenize,
)

MAX_STATEMENT_CHARS = 12_000
NAMED_DEFINITIONS = {"notation", "definition", "recursive-definition"}
CONSTRUCT_KINDS = NAMED_DEFINITIONS | {"struct", "abbreviation", "phrase", "inductive"}
SOURCE_FIELDS = ", d.source_path AS definition_path, d.line_start AS definition_line "
SOURCE_JOIN = " LEFT JOIN commands d ON d.id=c.declaration_id "
INDEX_TOKEN_RE = re.compile(r"[a-z][a-z0-9]+|[\u4e00-\u9fff]+")
SPECIALIZED_RE = re.compile(r"\b(?:specialised|specialized)\s+to\b", re.IGNORECASE)
GENERIC_NAMESPACE_TOKENS = {
    "algebra",
    "analysis",
    "field",
    "group",
    "measure",
    "module",
    "nat",
    "order",
    "ring",
    "set",
    "space",
    "topology",
}
# Derived/support declarations are useful, but a query for a concept should
# prefer the canonical statement over its elim/intro/guard helpers.
DOMAIN_ACRONYMS = {"ufd", "pid"}
AUXILIARY_TOKENS = {
    "adjoin",
    "atomic",
    "data",
    "elim",
    "guards",
    "intro",
    "product",
    "refl",
    "symm",
    "trans",
}


def _field_tokens(value: str | None) -> list[str]:
    return INDEX_TOKEN_RE.findall(value) if value else []


def _same_lemma(left: str, right: str) -> bool:
    """Treat inflectional variants as one core concept for coverage gating."""
    if left == right:
        return True
    if left.startswith(right) or right.startswith(left):
        return True
    common = 0
    for a, b in zip(left, right, strict=False):
        if a != b:
            break
        common += 1
    return common >= 6 and common >= 0.75 * min(len(left), len(right))


CORE_SKIP_TOKENS = {
    "build",
    "calculate",
    "compute",
    "construct",
    "create",
    "define",
    "find",
    "give",
    "instantiate",
    "look",
    "need",
    "prove",
    "search",
    "show",
    "want",
    "创建",
    "构造",
    "新建",
    "定义",
    "证明",
    "求证",
    "查询",
    "搜索",
    "寻找",
    "计算",
    "给出",
}


def _core_groups(tokens: list[str], idf: dict[str, float], limit: int = 2) -> list[list[str]]:
    """Pick the leading content concepts, merging inflectional variants.

    The core noun phrase usually comes first ("fraction field ..."); the later
    words are context.  Intent verbs such as "construct" are skipped, and
    inflectional variants are merged so a Chinese expansion such as
    拓扑空间 -> topological space + topology does not require both forms.
    """
    groups: list[list[str]] = []
    for token in tokens:
        if token in CORE_SKIP_TOKENS:
            continue
        for group in groups:
            if any(_same_lemma(token, member) for member in group):
                group.append(token)
                break
        else:
            if len(groups) < limit:
                groups.append([token])
    return groups


def _phrase_weight(
    query_bigrams: set[tuple[str, str]],
    field_tokens: list[str],
    idf: dict[str, float],
) -> float:
    if not query_bigrams or len(field_tokens) < 2:
        return 0.0
    field_bigrams = set(zip(field_tokens, field_tokens[1:], strict=False))
    return sum(
        idf.get(left, 1.0) + idf.get(right, 1.0)
        for left, right in query_bigrams & field_bigrams
    )


class SearchService:
    def __init__(self, store: IndexStore, terminology: Terminology | None = None):
        self.store = store
        self.terminology = terminology or Terminology()
        self._stats: IndexStats | None = None
        self._idf_cache: dict[str, float] = {}
        self._last_fresh_check = 0.0
        self.freshness_ms = float(os.environ.get("FELIX_SEARCH_FRESHNESS_MS", "2000"))

    def initialize(self, *, force: bool = False) -> IndexStats:
        stats = self.store.ensure_current(force=force)
        if self._stats is None or self._stats.tree_hash != stats.tree_hash:
            self._idf_cache.clear()
        self._stats = stats
        self._last_fresh_check = time.monotonic()
        return self._stats

    def _token_idf(self, tokens: list[str]) -> dict[str, float]:
        """Document-frequency weights, so a rare head term outranks common filler."""
        self._stats = self._stats or self.initialize()
        missing = [token for token in tokens if token not in self._idf_cache]
        if missing:
            with self.store.read() as connection:
                total = connection.execute("SELECT count(*) FROM commands_fts").fetchone()[0]
                for token in missing:
                    try:
                        frequency = connection.execute(
                            "SELECT count(*) FROM commands_fts WHERE commands_fts MATCH ?",
                            (f'"{token}"',),
                        ).fetchone()[0]
                    except sqlite3.OperationalError:
                        frequency = 0
                    self._idf_cache[token] = min(
                        8.0, math.log((total + 1) / (frequency + 1)) + 1
                    )
        return {token: self._idf_cache.get(token, 1.0) for token in tokens}

    def _ensure_fresh(self) -> None:
        if (
            self._stats is None
            or (time.monotonic() - self._last_fresh_check) * 1000 >= self.freshness_ms
        ):
            self.initialize()

    def _index_metadata(self) -> dict:
        stats = self._stats or self.initialize()
        return {
            "tree_hash": stats.tree_hash,
            "indexed_commands": stats.commands,
            "index_warm": stats.warm,
        }

    @staticmethod
    def _filter_sql(kind: str | None, namespace: str | None) -> tuple[str, list[str]]:
        clauses: list[str] = []
        params: list[str] = []
        if kind:
            normalized = kind.strip().lower()
            if normalized == "operator":
                normalized = "notation"
            if normalized == "command":
                clauses.append("c.kind IN ('notation', 'phrase')")
            else:
                clauses.append("c.kind=?")
                params.append(normalized)
        if namespace:
            # substr is case-sensitive and treats %/_ literally, unlike LIKE.
            clauses.append("(c.namespace=? OR substr(c.namespace, 1, length(?)+1)=?)")
            normalized_namespace = namespace.strip("/")
            params.extend((normalized_namespace, normalized_namespace, normalized_namespace + "/"))
        return (" AND " + " AND ".join(clauses)) if clauses else "", params

    def _candidates(
        self,
        query: str,
        tokens: list[str],
        idf: dict[str, float],
        kind: str | None,
        namespace: str | None,
        limit: int,
    ) -> dict[str, dict]:
        filters, filter_params = self._filter_sql(kind, namespace)
        folded = normalize_lookup(query)
        base_folded = normalize_lookup(command_base(query))
        candidates: dict[str, dict] = {}
        candidate_cap = max(60, min(240, limit * 20))
        with self.store.read() as connection:
            exact_sql = (
                "SELECT c.*, NULL AS bm25, 0 AS usage_count, "
                "NULL AS index_label, NULL AS index_name, "
                "NULL AS index_purpose, NULL AS index_signature"
                + SOURCE_FIELDS
                + " FROM commands c"
                + SOURCE_JOIN
                + "WHERE "
                "(c.command_fold=? OR c.label_fold=? OR c.command_fold=?) "
                + filters
                + " ORDER BY c.command_fold, c.id LIMIT ?"
            )
            for row in connection.execute(
                exact_sql,
                (folded, folded, base_folded, *filter_params, candidate_cap),
            ):
                candidates[row["id"]] = {"row": row, "mode": "exact"}
            if any(c["mode"] == "exact" for c in candidates.values()):
                return candidates
            if not re.search(r"\s", query):
                prefix_sql = (
                    "SELECT c.*, NULL AS bm25, 0 AS usage_count, "
                    "NULL AS index_label, NULL AS index_name, "
                    "NULL AS index_purpose, NULL AS index_signature"
                    + SOURCE_FIELDS
                    + " FROM commands c"
                    + SOURCE_JOIN
                    + "WHERE "
                    "((c.command_fold >= ? AND c.command_fold < ?) OR "
                    "(c.label_fold >= ? AND c.label_fold < ?)) "
                    + filters
                    + " ORDER BY c.command_fold, c.id LIMIT ?"
                )
                upper = folded + "\uffff"
                for row in connection.execute(
                    prefix_sql,
                    (folded, upper, folded, upper, *filter_params, candidate_cap),
                ):
                    candidates.setdefault(row["id"], {"row": row, "mode": "prefix"})
            if not tokens:
                return candidates
            fts_sql = (
                "SELECT c.*, commands_fts.label AS index_label, "
                "commands_fts.name AS index_name, "
                "commands_fts.purpose AS index_purpose, "
                "commands_fts.signature AS index_signature, "
                "bm25(commands_fts, 0, 18, 10, 5, 2, 3, 1) AS bm25, "
                "(SELECT count(*) FROM usages u WHERE u.target=c.usage_key AND "
                "u.target_kind=CASE WHEN c.kind='notation' THEN 'notation' ELSE 'label' END) "
                "AS usage_count"
                + SOURCE_FIELDS
                + " FROM commands_fts JOIN commands c ON c.id=commands_fts.id"
                + SOURCE_JOIN
                + "WHERE commands_fts MATCH ?"
                + filters
                + " ORDER BY bm25, c.id LIMIT ?"
            )

            def add_fts_rows(match: str, mode: str, cap: int) -> None:
                try:
                    rows = list(
                        connection.execute(fts_sql, (match, *filter_params, cap))
                    )
                except sqlite3.OperationalError:
                    return
                for row in rows:
                    existing = candidates.get(row["id"])
                    if existing is None:
                        candidates[row["id"]] = {"row": row, "mode": mode}
                    elif existing["row"]["bm25"] is None and row["bm25"] is not None:
                        # Preserve exact/prefix status while adding an FTS score.
                        existing["row"] = row

            and_match = fts_query(tokens, "AND")
            if and_match:
                add_fts_rows(and_match, "and", candidate_cap)
            and_count = len(candidates)
            if len(tokens) >= 2:
                # Natural-language queries often start with the concept name
                # ("finite product of ...") while later context words may be absent
                # from a terse NOTATION.md row.  Retrieve label/name head matches
                # explicitly so AND retrieval cannot drop the constructor.
                head = " AND ".join(f'"{token}"' for token in tokens[:2])
                add_fts_rows(f"{{label name}} : ({head})", "label-prefix", min(candidate_cap, 60))
            if and_count < max(limit, 10):
                # Bounded OR is a last-resort recall channel.  Restricting it to
                # the three highest-IDF terms keeps it discriminative and avoids
                # ranking thousands of documents that share only filler words.
                or_tokens = sorted(
                    tokens, key=lambda token: idf.get(token, 1.0), reverse=True
                )[:3]
                or_match = fts_query(or_tokens, "OR")
                if or_match:
                    add_fts_rows(or_match, "or", min(candidate_cap, 100))
        return candidates

    def _score(
        self,
        query: str,
        tokens: list[str],
        idf: dict[str, float],
        candidate: dict,
        context: SearchContext | None,
        intent_query: str | None = None,
    ) -> tuple[float, list[str]]:
        row = candidate["row"]
        command = row["command"]
        label = row["label"]
        command_fold = normalize_lookup(command)
        label_fold = normalize_lookup(label)
        query_fold = normalize_lookup(query)
        base_fold = normalize_lookup(command_base(query))
        usage_fold = normalize_lookup(row["usage_key"])
        kind = row["kind"]
        definitional = kind in NAMED_DEFINITIONS or kind == "struct"
        score = 0.0
        reasons: list[str] = []
        is_command = kind in ("notation", "phrase")
        if is_command and command_fold == query_fold:
            score += 12000
            reasons.append("exact-command")
        if label_fold == query_fold and label_fold:
            score += 11000
            reasons.append("exact-label")
        if kind == "notation" and usage_fold == base_fold and base_fold:
            score += 10000
            reasons.append("exact-notation-base")
        if is_command and command_fold.startswith(query_fold) and query_fold:
            score += 4500 + 600 * len(query_fold) / len(command_fold)
            reasons.append("command-prefix")
        if label_fold.startswith(query_fold) and label_fold:
            score += 3500 + 400 * len(query_fold) / len(label_fold)
            reasons.append("label-prefix")
        if kind == "notation":
            score += 250

        intent_text = intent_query if intent_query is not None else query
        construct = bool(
            re.search(
                r"创建|构造|新建|定义|记号|\b(?:construct|create|define|build|instantiate|notation|operator)\b",
                intent_text,
                re.IGNORECASE,
            )
        )
        prove = bool(
            re.search(
                r"证明|求证|推出|定理|引理|"
                r"\b(?:prove|proof|theorem|lemma|show|implies?|attains?|attained|"
                r"attaining|stabilizes?|stabilized|stabilizing)\b|"
                r"\bunique\s+factorization(?!\s+domains?)\b|"
                r"\b(?:equality|equalities|eq)\b|"
                r"\bup\s+to\s+associates\b",
                intent_text,
                re.IGNORECASE,
            )
        )
        intended_kind = context.intended_kind if context else None
        if intended_kind == "construct":
            construct = True
        elif intended_kind == "prove":
            prove = True

        qset = set(tokens)
        core_groups = _core_groups(tokens, idf, limit=1)
        qbigrams = set(zip(tokens, tokens[1:], strict=False))
        if row["index_label"] is not None:
            label_tokens = _field_tokens(row["index_label"])
            name_tokens = _field_tokens(row["index_name"])
            purpose_tokens = _field_tokens(row["index_purpose"])
            signature_tokens = _field_tokens(row["index_signature"][:12000])
        else:
            label_tokens = tokenize(label, self.terminology, drop_stopwords=False)
            name_tokens = tokenize(
                " ".join((command, row["usage_key"])),
                self.terminology,
                drop_stopwords=False,
            )
            purpose_tokens = tokenize(row["purpose"], self.terminology, drop_stopwords=False)
            signature_tokens = tokenize(
                row["signature"][:12000], self.terminology, drop_stopwords=False
            )
        section_tokens = tokenize(row["section"], self.terminology, drop_stopwords=False)
        namespace_tokens = set(
            tokenize(row["namespace"].replace("/", " "), self.terminology, drop_stopwords=False)
        )

        if tokens:
            query_weight = sum(idf.get(token, 1.0) for token in tokens) or 1.0

            def coverage(field_tokens: list[str]) -> float:
                # Rare query terms matter more: "associated" should not be traded
                # away for the common words "element", "unit", or "ring".
                return sum(idf.get(token, 1.0) for token in qset & set(field_tokens)) / query_weight

            label_coverage = coverage(label_tokens)
            name_coverage = coverage(name_tokens)
            purpose_coverage = coverage(purpose_tokens)
            signature_coverage = coverage(signature_tokens)
            section_coverage = coverage(section_tokens)
            union_tokens = (
                set(label_tokens)
                | set(name_tokens)
                | set(purpose_tokens)
                | set(signature_tokens)
                | set(section_tokens)
            )
            candidate["union_tokens"] = union_tokens
            concept_coverage = coverage(list(union_tokens))
            # Field order is deliberate: label, name, purpose, then weak location text.
            score += (
                label_coverage * 3200
                + name_coverage * 2400
                + purpose_coverage * 1800
                + signature_coverage * 600
                + section_coverage * 600
            )
            score += concept_coverage * 500
            if concept_coverage == 1:
                # A candidate that covers the whole query should clearly beat
                # unrelated definitions that share only one generic head word.
                score += 1500
                reasons.append("all-query-concepts")
            label_matched = label_coverage >= 0.75
            if label_matched:
                reasons.append("label-match")
            if (qset & DOMAIN_ACRONYMS) & set(label_tokens[:1]):
                # An explicit domain acronym (UFD/PID) prefixes the command
                # label; prefer the abbreviation's own interface over long
                # expansion theorems that merely spell the acronym out.
                score += 700
                reasons.append("domain-acronym")
            if not label_matched and name_coverage >= 0.75:
                reasons.append("name-match")
            if purpose_coverage >= 0.999 and len(tokens) >= 2:
                reasons.append("purpose-match")
            label_set = set(label_tokens)
            if core_groups and any(
                any(token in label_set for token in group) for group in core_groups[:1]
            ):
                # The leading concept should be visible in the declaration name.
                # Definitions/constructors are the canonical record for a concept
                # query; theorems get a smaller hint.  For a long, specific query
                # a short generic label should not collect the full bonus.
                core_bonus = 600
                if definitional and (label_coverage >= 0.5 or len(tokens) <= 4):
                    core_bonus = 1600
                score += core_bonus
            auxiliary = (label_set - qset) & AUXILIARY_TOKENS
            if auxiliary:
                score -= 80 * len(auxiliary)
            if (
                SPECIALIZED_RE.search(row["purpose"] or "")
                and not (namespace_tokens & qset)
            ):
                # "Specialised to X" is a derived corollary; when the query does
                # not name X, the general statement should come first.
                score -= 800
            domain_qualifiers = (
                (label_set - qset) & namespace_tokens - GENERIC_NAMESPACE_TOKENS
            )
            if domain_qualifiers:
                # A label such as gaussian_* should not outrank the general
                # concept when the query does not mention that subdomain.
                score -= 900 * len(domain_qualifiers)
            if not prove and label_set and label_set <= qset:
                # The label asks for nothing beyond the query concepts; reward this
                # focused match over a long compound name that merely shares words.
                score += 2500
            if (
                not prove
                and kind in NAMED_DEFINITIONS
                and len(label_tokens) >= 2
                and tokens[: len(label_tokens)] == label_tokens
            ):
                # The query starts with exactly this constructor label.  Structs
                # are often context ("... of a topological space"), so they do
                # not receive this head-command bonus.
                score += 2500

            def phrases(field_tokens: list[str]) -> float:
                return _phrase_weight(qbigrams, field_tokens, idf) / query_weight

            label_phrases = phrases(label_tokens)
            name_phrases = phrases(name_tokens)
            purpose_phrases = phrases(purpose_tokens)
            section_phrases = phrases(section_tokens)
            score += (
                label_phrases * 1200
                + name_phrases * 800
                + purpose_phrases * 600
                + section_phrases * 500
            )
            if label_phrases:
                reasons.append("label-phrase")
            if name_phrases and not label_phrases:
                reasons.append("name-phrase")
            if purpose_phrases:
                reasons.append("purpose-phrase")
            if section_phrases:
                reasons.append("section-phrase")

        if row["bm25"] is not None:
            score += min(1800, max(0, -float(row["bm25"]) * 100))

        if construct and not prove:
            if kind in CONSTRUCT_KINDS:
                score += 1800 if kind == "notation" else 1100
                reasons.append("constructor-intent")
            elif kind in PROOF_KINDS:
                score -= 900
        if prove and not construct and kind in PROOF_KINDS:
            # Prefer the main theorem over proposition/lemma/corollary variants
            # when the query is phrased as a result to prove.
            score += 1300 if kind == "theorem" else 1200
            reasons.append("proof-intent")
        if not construct and not prove and 2 <= len(tokens) <= 5:
            # A short bare noun phrase is usually a request for the concept's
            # definition or constructor, not a specialized theorem.  Longer
            # phrases can describe a theorem ("... attains a maximum"), so keep
            # the kind prior conservative there.
            if definitional:
                score += 1200
                reasons.append("definitional-intent")
            elif kind in PROOF_KINDS:
                score -= 250
        if row["source_path"]:
            score += 60
        usage_count = int(row["usage_count"] or 0)
        if usage_count:
            score += min(180, math.log1p(usage_count) * 35)
        if context and context.current_file and row["source_path"] == context.current_file:
            score -= 30  # Prefer reusable results from other modules over the file being edited.
        return score, list(dict.fromkeys(reasons))

    def search(
        self,
        query: str,
        *,
        kind: str | None = None,
        namespace: str | None = None,
        limit: int = 5,
        context: SearchContext | None = None,
        explain: bool = False,
        refresh: bool = False,
    ) -> dict:
        started = time.perf_counter()
        if refresh:
            # Editing agents often search immediately after writing a new file;
            # the normal freshness window can still describe the previous tree.
            self.initialize()
        else:
            self._ensure_fresh()
        query = compact(query)
        if not query:
            raise ValueError("query must not be empty")
        tokens = tokenize(query, self.terminology)
        intent_query = self.terminology.expand(query)
        idf = self._token_idf(tokens)
        candidates = self._candidates(query, tokens, idf, kind, namespace, limit)
        ranked = []
        for candidate in candidates.values():
            score, reasons = self._score(
                query, tokens, idf, candidate, context, intent_query
            )
            row = candidate["row"]
            ranked.append((score, row, reasons, candidate))
        ranked.sort(
            key=lambda item: (
                -item[0],
                len(item[1]["command"]),
                item[1]["command"].casefold(),
                item[1]["id"],
            )
        )
        core_groups = _core_groups(tokens, idf)
        exact_match = any(
            candidate["mode"] == "exact" for candidate in candidates.values()
        )
        confidence = "high"
        missing_core_terms: list[str] = []
        if exact_match:
            ranked_confident = ranked
        else:
            ranked_confident = [
                item
                for item in ranked
                if all(
                    any(token in item[3].get("union_tokens", set()) for token in group)
                    for group in core_groups
                )
            ]
        if not ranked_confident:
            confidence = "low"
            def group_hits(item: tuple) -> int:
                union = item[3].get("union_tokens", set())
                return sum(
                    any(token in union for token in group) for group in core_groups
                )

            best = max(ranked, key=group_hits, default=None)
            best_union = best[3].get("union_tokens", set()) if best else set()
            missing_core_terms = [
                group[0]
                for group in core_groups
                if not any(token in best_union for token in group)
            ]
            ranked = []
        else:
            ranked = ranked_confident
        results = []
        for score, row, reasons, _candidate in ranked[:limit]:
            notation_source = (
                f"NOTATION.md:{row['line_start']}" if row["origin_file"] == "NOTATION.md" else None
            )
            if row["definition_path"]:
                source = f"{row['definition_path']}:{row['definition_line']}"
            elif row["origin_file"] == "NOTATION.md":
                # Never combine a TeX path with a NOTATION.md line number.
                source = row["source_path"] or notation_source
            else:
                source = f"{row['source_path']}:{row['line_start']}"
            item = {
                "id": row["id"],
                "command": row["command"],
                "purpose": compact(row["purpose"], 220),
                "kind": row["kind"],
                "source": source,
            }
            if explain:
                item["explain"] = {
                    "score": round(score, 1),
                    "reasons": reasons[:3],
                }
            results.append(item)
        response = {
            "query": query,
            "confidence": confidence,
            "count": len(results),
            "results": results,
            "timing_ms": round((time.perf_counter() - started) * 1000, 3),
            "index": self._index_metadata(),
        }
        if confidence == "low":
            response["missing_core_terms"] = missing_core_terms
            response["notice"] = (
                "No indexed command covers the query's core terms; "
                "results are omitted instead of returning partial matches."
            )
        return response

    def get(self, command_id: str) -> dict | None:
        started = time.perf_counter()
        self._ensure_fresh()
        command = self.store.get(command_id)
        if command is None:
            return None
        linked = self.store.get_by_id(command.declaration_id)
        definition = linked if linked is not None else command
        statement = definition.signature
        if linked is None and command.origin_file == "NOTATION.md":
            source = {
                "path": command.source_path or "NOTATION.md",
                "line_start": None,
                "line_end": None,
            }
        else:
            source = {
                "path": definition.source_path,
                "line_start": definition.line_start,
                "line_end": definition.line_end,
            }
        result = {
            "found": True,
            "id": command.id,
            "command": command.command,
            "kind": command.kind,
            "label": command.label or None,
            "arity": command.arity,
            "purpose": command.purpose,
            "namespace": command.namespace,
            "statement": statement[:MAX_STATEMENT_CHARS],
            "statement_truncated": len(statement) > MAX_STATEMENT_CHARS,
            "definition_id": definition.id if linked is not None else None,
            "imports": list(definition.imports),
            "source": source,
            "notation_source": {
                "path": "NOTATION.md",
                "line": command.line_start,
            }
            if command.origin_file == "NOTATION.md"
            else None,
            "timing_ms": round((time.perf_counter() - started) * 1000, 3),
            "index": self._index_metadata(),
        }
        return result

    def find_usages(self, command_id: str, *, limit: int = 3) -> dict | None:
        started = time.perf_counter()
        self._ensure_fresh()
        command = self.store.get(command_id)
        if command is None:
            return None
        results = self.store.usages_for(command, limit)
        return {
            "found": True,
            "id": command.id,
            "command": command.command,
            "count": len(results),
            "results": results,
            "timing_ms": round((time.perf_counter() - started) * 1000, 3),
            "index": self._index_metadata(),
        }
