"""Normalization and deterministic tokenization for exact and FTS search."""

from __future__ import annotations

import json
import re
import unicodedata
from functools import lru_cache
from importlib import resources

GREEK = {
    "σ": " sigma ",
    "Σ": " sigma ",
    "μ": " mu ",
    "λ": " lambda ",
    "φ": " phi ",
    "π": " pi ",
    "α": " alpha ",
    "β": " beta ",
}
STOPWORDS = {
    "a",
    "an",
    "and",
    "are",
    "as",
    "at",
    "be",
    "by",
    "can",
    "command",
    "construct",
    "create",
    "current",
    "definition",
    "do",
    "does",
    "existing",
    "find",
    "for",
    "from",
    "give",
    "how",
    "i",
    "in",
    "is",
    "it",
    "library",
    "make",
    "me",
    "need",
    "of",
    "on",
    "operator",
    "or",
    "original",
    "please",
    "prove",
    "show",
    "some",
    "term",
    "that",
    "the",
    "theorem",
    "there",
    "to",
    "tool",
    "up",
    "use",
    "using",
    "we",
    "what",
    "where",
    "with",
}
TOKEN_CANON = {
    "prod": "product",
    "products": "product",
    "mul": "product",
    "multiplication": "product",
    "multiplicative": "product",
    "multiplied": "product",
    "multiply": "product",
    "multiplies": "product",
    "multiplying": "product",
    "sums": "sum",
    "naturals": "natural",
    "numbers": "number",
    "valuations": "valuation",
    "primes": "prime",
    "sets": "set",
    "map": "function",
    "maps": "function",
    "mapping": "function",
    "mappings": "function",
    "functions": "function",
    "attains": "attain",
    "compactness": "compact",
    "max": "maximum",
    "maxima": "maximum",
    "min": "minimum",
    "minima": "minimum",
}
# English inflection is normalized on both the indexed text and the query so that
# "associated", "associates", and "associate" land on the same term.  The rules stay
# deliberately conservative; stemmers that rewrite too aggressively hurt exact names.
STEM_EXCEPTIONS = {
    "analysis",
    "basis",
    "being",
    "bring",
    "class",
    "during",
    "everything",
    "king",
    "mathematics",
    "nothing",
    "physics",
    "ring",
    "series",
    "sing",
    "something",
    "species",
    "spring",
    "string",
    "thing",
    "wing",
}


def stem_word(word: str) -> str:
    """Conservative English inflection removal used for both index and query terms."""
    if word in STEM_EXCEPTIONS or len(word) <= 3 or not word.isalpha():
        return word
    if word.endswith("ibility") and len(word) > 8:
        word = word[:-6] + "ible"
    elif word.endswith("ivity") and len(word) > 7:
        word = word[:-5] + "ive"
    elif word.endswith("ies") and len(word) > 4:
        word = word[:-3] + "y"
    elif word.endswith(("sses", "xes", "ches", "shes", "zes")):
        word = word[:-2]
    elif word.endswith("s") and not word.endswith(("ss", "us", "is")):
        word = word[:-1]
    if word.endswith("ly") and len(word) > 4:
        word = word[:-2]
    if word.endswith("ied") and len(word) > 4:
        word = word[:-3] + "y"
    elif word.endswith("ed") and len(word) > 4 and not word.endswith("eed"):
        word = word[:-2]
    elif (
        word.endswith("ing")
        and len(word) > 5
        and not word.endswith(("ring", "thing", "king", "wing", "sing", "being"))
    ):
        word = word[:-3]
        if len(word) > 2 and word[-1] == word[-2] and word[-1] not in "lsz":
            word = word[:-1]
    if word.endswith("e") and len(word) > 5 and not word.endswith("ee"):
        word = word[:-1]
    return word


@lru_cache(maxsize=65536)
def normalize_token(word: str) -> str:
    return stem_word(TOKEN_CANON.get(word, word))


def compact(text: str, limit: int | None = None) -> str:
    # str.split/join collapses all whitespace runs in C and is much faster than \s+.
    value = " ".join(text.split())
    if limit is not None and len(value) > limit:
        return value[: max(1, limit - 1)].rstrip() + "…"
    return value


@lru_cache(maxsize=65536)
def camel_to_snake(value: str) -> str:
    value = value.lstrip("\\")
    value = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1_\2", value)
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", value).lower()


@lru_cache(maxsize=65536)
def identifier_words(value: str) -> str:
    value = camel_to_snake(value)
    return value.replace("_", " ").replace("-", " ").replace("\\", " ")


def command_base(command: str) -> str:
    match = re.search(r"\\[A-Za-z][A-Za-z0-9]*", command)
    return match.group(0) if match else command.strip()


def command_arity(command: str) -> int | None:
    base = command_base(command)
    if not base.startswith("\\"):
        return None
    return len(re.findall(r"\{[^{}]*\}", command))


def normalize_lookup(value: str) -> str:
    return compact(value).casefold()


class Terminology:
    def __init__(self, extra: dict[str, list[str]] | None = None):
        raw = resources.files("felix_search_mcp").joinpath("synonyms.json").read_text("utf-8")
        self.synonyms: dict[str, list[str]] = json.loads(raw)
        if extra:
            for key, values in extra.items():
                self.synonyms[key] = list(dict.fromkeys([*self.synonyms.get(key, []), *values]))
        self._phrases = sorted(self.synonyms, key=len, reverse=True)

    def expand(self, query: str) -> str:
        value = query
        for phrase in self._phrases:
            if phrase in value:
                # Query expansion targets the predominantly English Felix comments.
                # Dropping the source phrase prevents unmatched Han tokens from
                # poisoning an FTS AND query; exact source text is still searchable
                # through the non-FTS command/label channels.
                value = value.replace(phrase, f" {' '.join(self.synonyms[phrase])} ")
        return value


def normalize_math(text: str) -> str:
    value = text if text.isascii() else unicodedata.normalize("NFKC", text)
    if not value.isascii():
        for symbol, replacement in GREEK.items():
            value = value.replace(symbol, replacement)
    if "\\" in value:
        value = re.sub(
            r"\\[A-Za-z][A-Za-z0-9]*", lambda m: " " + identifier_words(m.group(0)) + " ", value
        )
    if re.search(r"[a-z0-9][A-Z]", value):
        value = re.sub(
            r"\b[A-Za-z][A-Za-z0-9]*[A-Z][A-Za-z0-9]*\b",
            lambda m: " " + identifier_words(m.group(0)) + " ",
            value,
        )
    return value


def canonicalize_words(text: str) -> str:
    value = normalize_math(text).casefold()
    return re.sub(
        r"[a-z][a-z0-9]+",
        lambda match: normalize_token(match.group(0)),
        value,
    )


def tokenize(
    text: str, terminology: Terminology | None = None, *, drop_stopwords: bool = True
) -> list[str]:
    terminology = terminology or Terminology()
    value = normalize_math(terminology.expand(text)).casefold()
    candidates = re.findall(r"[a-z][a-z0-9]+|[\u4e00-\u9fff]+", value)
    has_latin = any(
        re.fullmatch(r"[a-z][a-z0-9]+", candidate)
        and (not drop_stopwords or candidate not in STOPWORDS)
        for candidate in candidates
    )
    tokens: list[str] = []
    for candidate in candidates:
        if re.fullmatch(r"[\u4e00-\u9fff]+", candidate):
            if has_latin or len(candidate) == 1:
                continue
            if len(candidate) <= 8:
                tokens.append(candidate)
            if len(candidate) > 2:
                tokens.extend(candidate[i : i + 2] for i in range(len(candidate) - 1))
        elif not drop_stopwords or candidate not in STOPWORDS:
            tokens.append(normalize_token(candidate))
    return list(dict.fromkeys(tokens))


def fts_query(tokens: list[str], operator: str = "AND") -> str:
    quoted = ['"' + token.replace('"', '""') + '"' for token in tokens[:16]]
    return f" {operator} ".join(quoted)
