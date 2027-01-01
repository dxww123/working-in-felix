"""Stable domain models shared by parsers, storage, search, and future tools."""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field


def stable_id(prefix: str, *parts: str) -> str:
    digest = hashlib.blake2b("\0".join(parts).encode("utf-8"), digest_size=12).hexdigest()
    return f"{prefix}_{digest}"


@dataclass(slots=True)
class Command:
    id: str
    command: str
    kind: str
    source_path: str
    origin_file: str
    line_start: int
    line_end: int
    declared_path: str = ""
    namespace: str = ""
    label: str = ""
    arity: int | None = None
    purpose: str = ""
    section: str = ""
    signature: str = ""
    imports: tuple[str, ...] = ()
    aliases: tuple[str, ...] = ()
    usage_key: str = ""
    declaration_id: str | None = None


@dataclass(slots=True)
class Usage:
    target: str
    target_kind: str
    source_path: str
    line: int
    excerpt: str


@dataclass(slots=True)
class ParsedFile:
    commands: list[Command] = field(default_factory=list)
    usages: list[Usage] = field(default_factory=list)


@dataclass(slots=True, frozen=True)
class IndexStats:
    tree_hash: str
    files: int
    commands: int
    usages: int
    changed_files: int
    index_ms: float
    warm: bool


@dataclass(slots=True, frozen=True)
class SearchContext:
    """Internal extension point; deliberately not exposed as a fourth MCP tool."""

    current_file: str | None = None
    goal: str | None = None
    available_imports: tuple[str, ...] = ()
    intended_kind: str | None = None
