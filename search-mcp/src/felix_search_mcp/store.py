"""Persistent SQLite index with stat-based warm checks and incremental TeX updates."""

from __future__ import annotations

import hashlib
import json
import os
import sqlite3
import threading
import time
from contextlib import contextmanager
from dataclasses import replace
from pathlib import Path

from .models import Command, IndexStats, Usage, stable_id
from .parser import link_notations, parse_lexicon, parse_notation, parse_tex
from .text import canonicalize_words, normalize_lookup

SCHEMA_VERSION = "10"
WATCHED_METADATA = ("NOTATION.md", "lexicon.tsv")
COMMAND_COLUMNS = (
    "id",
    "command",
    "command_fold",
    "label",
    "label_fold",
    "kind",
    "namespace",
    "arity",
    "purpose",
    "section",
    "signature",
    "source_path",
    "declared_path",
    "origin_file",
    "line_start",
    "line_end",
    "imports_json",
    "aliases_json",
    "usage_key",
    "declaration_id",
)


def default_db_path(library_root: Path) -> Path:
    if override := os.environ.get("FELIX_SEARCH_DB"):
        return Path(override).expanduser().resolve()
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    root_id = hashlib.blake2b(str(library_root).encode(), digest_size=8).hexdigest()
    return cache / "felix-search-mcp" / root_id / "index.sqlite3"


class IndexStore:
    def __init__(self, library_root: str | Path, db_path: str | Path | None = None):
        self.library_root = Path(library_root).expanduser().resolve()
        if not self.library_root.is_dir():
            raise ValueError(f"Felix library root is not a directory: {self.library_root}")
        self.db_path = (
            Path(db_path).expanduser().resolve() if db_path else default_db_path(self.library_root)
        )
        self._sync_lock = threading.RLock()
        self._connect_lock = threading.Lock()
        self._schema_ready = False
        self._manifest_cache: dict[str, tuple[str, int, int]] | None = None
        self._stats_cache: IndexStats | None = None

    def connect(self) -> sqlite3.Connection:
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        connection = sqlite3.connect(self.db_path, timeout=10, check_same_thread=False)
        connection.row_factory = sqlite3.Row
        connection.execute("PRAGMA synchronous=NORMAL")
        connection.execute("PRAGMA foreign_keys=ON")
        connection.execute("PRAGMA busy_timeout=10000")
        if not self._schema_ready:
            with self._connect_lock:
                if not self._schema_ready:
                    if self._schema_needs_reset(connection):
                        self._drop_schema(connection)
                    connection.execute("PRAGMA journal_mode=WAL")
                    self._initialize_schema(connection)
                    self._schema_ready = True
        return connection

    @staticmethod
    def _schema_needs_reset(connection: sqlite3.Connection) -> bool:
        commands = connection.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='commands'"
        ).fetchone()
        if not commands:
            return False
        version = connection.execute(
            "SELECT value FROM metadata WHERE key='schema_version'"
        ).fetchone()
        return not version or version[0] != SCHEMA_VERSION

    @staticmethod
    def _drop_schema(connection: sqlite3.Connection) -> None:
        connection.executescript("""
            DROP TABLE IF EXISTS commands_fts;
            DROP TABLE IF EXISTS commands;
            DROP TABLE IF EXISTS usages;
            DROP TABLE IF EXISTS files;
            DROP TABLE IF EXISTS metadata;
        """)

    @contextmanager
    def read(self):
        connection = self.connect()
        try:
            yield connection
        finally:
            connection.close()

    @staticmethod
    def _initialize_schema(connection: sqlite3.Connection) -> None:
        connection.executescript("""
            CREATE TABLE IF NOT EXISTS metadata (key TEXT PRIMARY KEY, value TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS files (
                path TEXT PRIMARY KEY, sha256 TEXT NOT NULL, size INTEGER NOT NULL,
                mtime_ns INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS commands (
                id TEXT PRIMARY KEY, command TEXT NOT NULL, command_fold TEXT NOT NULL,
                label TEXT NOT NULL, label_fold TEXT NOT NULL, kind TEXT NOT NULL,
                namespace TEXT NOT NULL, arity INTEGER, purpose TEXT NOT NULL,
                section TEXT NOT NULL, signature TEXT NOT NULL, source_path TEXT NOT NULL,
                declared_path TEXT NOT NULL, origin_file TEXT NOT NULL,
                line_start INTEGER NOT NULL, line_end INTEGER NOT NULL,
                imports_json TEXT NOT NULL, aliases_json TEXT NOT NULL,
                usage_key TEXT NOT NULL, declaration_id TEXT
            );
            CREATE INDEX IF NOT EXISTS commands_label_idx ON commands(label);
            CREATE INDEX IF NOT EXISTS commands_fold_idx ON commands(command_fold);
            CREATE INDEX IF NOT EXISTS commands_label_fold_idx ON commands(label_fold);
            CREATE INDEX IF NOT EXISTS commands_kind_namespace_idx ON commands(kind, namespace);
            CREATE INDEX IF NOT EXISTS commands_usage_idx ON commands(usage_key);
            CREATE TABLE IF NOT EXISTS usages (
                id INTEGER PRIMARY KEY, target TEXT NOT NULL, target_kind TEXT NOT NULL,
                source_path TEXT NOT NULL, line INTEGER NOT NULL, excerpt TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS usages_target_idx
                ON usages(target_kind, target, source_path);
            CREATE VIRTUAL TABLE IF NOT EXISTS commands_fts USING fts5(
                id UNINDEXED, label, name, purpose, signature, section, namespace
            );
        """)

    @staticmethod
    def _hash(path: Path) -> str:
        digest = hashlib.sha256()
        with path.open("rb") as handle:
            for chunk in iter(lambda: handle.read(1024 * 1024), b""):
                digest.update(chunk)
        return digest.hexdigest()

    def _scan(self) -> dict[str, tuple[int, int, Path]]:
        files: dict[str, tuple[int, int, Path]] = {}
        for path in self.library_root.rglob("*.tex"):
            if path.is_file():
                stat = path.stat()
                relative = path.relative_to(self.library_root).as_posix()
                files[relative] = (stat.st_size, stat.st_mtime_ns, path)
        for name in WATCHED_METADATA:
            path = self.library_root / name
            if path.is_file():
                stat = path.stat()
                files[name] = (stat.st_size, stat.st_mtime_ns, path)
        return files

    @staticmethod
    def _tree_hash(files: dict[str, str]) -> str:
        digest = hashlib.sha256()
        for path, sha in sorted(files.items()):
            digest.update(path.encode("utf-8"))
            digest.update(b"\0")
            digest.update(sha.encode("ascii"))
            digest.update(b"\n")
        return digest.hexdigest()

    @staticmethod
    def _changed_paths(scanned, manifest) -> list[str]:
        return [
            path
            for path in set(scanned) | set(manifest)
            if path not in manifest
            or path not in scanned
            or scanned[path][0] != manifest[path][1]
            or scanned[path][1] != manifest[path][2]
        ]

    def ensure_current(self, *, force: bool = False) -> IndexStats:
        started = time.perf_counter()
        with self._sync_lock:
            scanned = self._scan()
            if self._manifest_cache is not None and self._stats_cache is not None and not force:
                changed = self._changed_paths(scanned, self._manifest_cache)
                if not changed:
                    return replace(
                        self._stats_cache,
                        changed_files=0,
                        index_ms=round((time.perf_counter() - started) * 1000, 3),
                        warm=True,
                    )
            with self.connect() as connection:
                manifest = {
                    row["path"]: (row["sha256"], row["size"], row["mtime_ns"])
                    for row in connection.execute("SELECT * FROM files")
                }
                changed = self._changed_paths(scanned, manifest)
                schema_changed = connection.execute(
                    "SELECT value FROM metadata WHERE key='schema_version'"
                ).fetchone()
                schema_changed = not schema_changed or schema_changed[0] != SCHEMA_VERSION
                if schema_changed and manifest:
                    # Version changes affect only the disposable cache, never library source.
                    self._drop_schema(connection)
                    self._initialize_schema(connection)
                    manifest = {}
                    changed = list(scanned)
                if not changed and not force and manifest and not schema_changed:
                    stats = self._stats(connection, 0, started, True)
                else:
                    metadata_changed = (
                        force
                        or schema_changed
                        or not manifest
                        or any(path in WATCHED_METADATA for path in changed)
                    )
                    if metadata_changed:
                        self._full_rebuild(connection, scanned)
                    else:
                        self._incremental_update(connection, scanned, changed)
                    stats = self._stats(connection, len(changed), started, False)
            # Commit succeeds before the process-local cache is marked valid.
            self._manifest_cache = {
                row["path"]: (row["sha256"], row["size"], row["mtime_ns"])
                for row in connection.execute("SELECT * FROM files")
            }
            self._stats_cache = stats
            connection.close()
            return stats

    def _full_rebuild(
        self,
        connection: sqlite3.Connection,
        scanned: dict[str, tuple[int, int, Path]],
    ) -> None:
        # The cache is disposable, so a bulk build can trade durability for speed.
        # These pragmas are per-connection and do not affect normal search reads.
        connection.execute("PRAGMA synchronous=OFF")
        connection.execute("PRAGMA temp_store=MEMORY")
        connection.execute("PRAGMA cache_size=-200000")
        hashes = {path: self._hash(item[2]) for path, item in scanned.items()}
        notation_path = self.library_root / "NOTATION.md"
        lexicon_path = self.library_root / "lexicon.tsv"
        commands = parse_notation(notation_path) if notation_path.exists() else []
        lexicon = parse_lexicon(lexicon_path) if lexicon_path.exists() else {}
        notation_bases = {c.usage_key for c in commands if c.kind == "notation"}
        usages: list[Usage] = []
        for relative, (_, _, path) in sorted(scanned.items()):
            if relative.endswith(".tex"):
                parsed = parse_tex(path, relative, notation_bases)
                commands.extend(parsed.commands)
                usages.extend(parsed.usages)
        self._deduplicate(commands)
        link_notations(commands, lexicon)
        connection.execute("DELETE FROM commands_fts")
        connection.execute("DELETE FROM commands")
        connection.execute("DELETE FROM usages")
        connection.execute("DELETE FROM files")
        # Maintaining the usage index while appending ~10^6 rows is much slower than
        # building it once after the bulk insert.
        connection.execute("DROP INDEX IF EXISTS usages_target_idx")
        self._insert_commands(connection, commands)
        self._insert_usages(connection, usages)
        connection.execute(
            "CREATE INDEX IF NOT EXISTS usages_target_idx "
            "ON usages(target_kind, target, source_path)"
        )
        self._insert_manifest(connection, scanned, hashes)
        self._set_metadata(connection, hashes)

    def _incremental_update(
        self,
        connection: sqlite3.Connection,
        scanned: dict[str, tuple[int, int, Path]],
        changed: list[str],
    ) -> None:
        hashes = {
            row["path"]: row["sha256"]
            for row in connection.execute("SELECT path, sha256 FROM files")
        }
        notation_bases = {
            row[0]
            for row in connection.execute(
                "SELECT DISTINCT usage_key FROM commands WHERE kind='notation'"
            )
        }
        for relative in sorted(changed):
            old_ids = [
                row[0]
                for row in connection.execute(
                    "SELECT id FROM commands WHERE origin_file=?",
                    (relative,),
                )
            ]
            connection.executemany(
                "DELETE FROM commands_fts WHERE id=?",
                ((command_id,) for command_id in old_ids),
            )
            connection.execute("DELETE FROM commands WHERE origin_file=?", (relative,))
            connection.execute("DELETE FROM usages WHERE source_path=?", (relative,))
            connection.execute("DELETE FROM files WHERE path=?", (relative,))
            hashes.pop(relative, None)
            if relative not in scanned:
                continue
            _, _, path = scanned[relative]
            sha = self._hash(path)
            hashes[relative] = sha
            size, mtime_ns, _ = scanned[relative]
            connection.execute(
                "INSERT INTO files(path, sha256, size, mtime_ns) VALUES (?, ?, ?, ?)",
                (relative, sha, size, mtime_ns),
            )
            if relative.endswith(".tex"):
                parsed = parse_tex(path, relative, notation_bases)
                self._deduplicate(parsed.commands, connection)
                self._insert_commands(connection, parsed.commands)
                self._insert_usages(connection, parsed.usages)
        commands = self._load_all(connection)
        link_notations(commands, {})
        for command in commands:
            if command.origin_file == "NOTATION.md":
                connection.execute(
                    "UPDATE commands SET declaration_id=?, source_path=?, namespace=? WHERE id=?",
                    (command.declaration_id, command.source_path, command.namespace, command.id),
                )
        self._set_metadata(connection, hashes)

    @staticmethod
    def _deduplicate(commands: list[Command], connection: sqlite3.Connection | None = None) -> None:
        existing = set()
        if connection is not None:
            existing = {row[0] for row in connection.execute("SELECT id FROM commands")}
        seen = set(existing)
        for command in commands:
            if command.id in seen:
                command.id = stable_id("x", command.id, str(command.line_start), command.command)
            seen.add(command.id)

    def _insert_manifest(
        self,
        connection: sqlite3.Connection,
        scanned: dict[str, tuple[int, int, Path]],
        hashes: dict[str, str],
    ) -> None:
        connection.executemany(
            "INSERT INTO files(path, sha256, size, mtime_ns) VALUES (?, ?, ?, ?)",
            [(path, hashes[path], item[0], item[1]) for path, item in sorted(scanned.items())],
        )

    def _set_metadata(self, connection: sqlite3.Connection, hashes: dict[str, str]) -> None:
        values = {"schema_version": SCHEMA_VERSION, "tree_hash": self._tree_hash(hashes)}
        connection.executemany(
            "INSERT INTO metadata(key, value) VALUES (?, ?) "
            "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
            values.items(),
        )

    def _stats(
        self,
        connection: sqlite3.Connection,
        changed: int,
        started: float,
        warm: bool,
    ) -> IndexStats:
        metadata = dict(connection.execute("SELECT key, value FROM metadata"))
        files = connection.execute("SELECT count(*) FROM files").fetchone()[0]
        commands = connection.execute("SELECT count(*) FROM commands").fetchone()[0]
        usages = connection.execute("SELECT count(*) FROM usages").fetchone()[0]
        return IndexStats(
            metadata.get("tree_hash", ""),
            files,
            commands,
            usages,
            changed,
            round((time.perf_counter() - started) * 1000, 3),
            warm,
        )

    @staticmethod
    def _command_values(command: Command) -> tuple:
        values = {
            "id": command.id,
            "command": command.command,
            "command_fold": normalize_lookup(command.command),
            "label": command.label,
            "label_fold": normalize_lookup(command.label),
            "kind": command.kind,
            "namespace": command.namespace,
            "arity": command.arity,
            "purpose": command.purpose,
            "section": command.section,
            "signature": command.signature,
            "source_path": command.source_path,
            "declared_path": command.declared_path,
            "origin_file": command.origin_file,
            "line_start": command.line_start,
            "line_end": command.line_end,
            "imports_json": json.dumps(command.imports, ensure_ascii=False),
            "aliases_json": json.dumps(command.aliases, ensure_ascii=False),
            "usage_key": command.usage_key,
            "declaration_id": command.declaration_id,
        }
        return tuple(values[column] for column in COMMAND_COLUMNS)

    def _insert_commands(self, connection: sqlite3.Connection, commands: list[Command]) -> None:
        placeholders = ",".join("?" for _ in COMMAND_COLUMNS)
        connection.executemany(
            f"INSERT INTO commands({','.join(COMMAND_COLUMNS)}) VALUES ({placeholders})",
            [self._command_values(command) for command in commands],
        )
        fts_rows = []
        for command in commands:
            # canonicalize_words already expands macros and CamelCase, so adding
            # identifier_words(...) here would only duplicate label/name tokens.
            fts_rows.append(
                (
                    command.id,
                    canonicalize_words(command.label),
                    canonicalize_words(command.command),
                    canonicalize_words(command.purpose),
                    canonicalize_words(command.signature),
                    canonicalize_words(command.section),
                    canonicalize_words(command.namespace.replace("/", " ").replace("_", " ")),
                )
            )
        connection.executemany(
            "INSERT INTO commands_fts(id, label, name, purpose, signature, section, namespace) "
            "VALUES (?, ?, ?, ?, ?, ?, ?)",
            fts_rows,
        )

    @staticmethod
    def _insert_usages(connection: sqlite3.Connection, usages: list[Usage]) -> None:
        connection.executemany(
            "INSERT INTO usages(target, target_kind, source_path, line, excerpt) "
            "VALUES (?, ?, ?, ?, ?)",
            [(u.target, u.target_kind, u.source_path, u.line, u.excerpt) for u in usages],
        )

    @staticmethod
    def _row_to_command(row: sqlite3.Row) -> Command:
        return Command(
            id=row["id"],
            command=row["command"],
            kind=row["kind"],
            source_path=row["source_path"],
            declared_path=row["declared_path"],
            origin_file=row["origin_file"],
            line_start=row["line_start"],
            line_end=row["line_end"],
            namespace=row["namespace"],
            label=row["label"],
            arity=row["arity"],
            purpose=row["purpose"],
            section=row["section"],
            signature=row["signature"],
            imports=tuple(json.loads(row["imports_json"])),
            aliases=tuple(json.loads(row["aliases_json"])),
            usage_key=row["usage_key"],
            declaration_id=row["declaration_id"],
        )

    def _load_all(self, connection: sqlite3.Connection) -> list[Command]:
        return [
            self._row_to_command(row)
            for row in connection.execute("SELECT * FROM commands ORDER BY id")
        ]

    def get(self, command_id: str) -> Command | None:
        with self.read() as connection:
            row = connection.execute("SELECT * FROM commands WHERE id=?", (command_id,)).fetchone()
            if row is None:
                row = connection.execute(
                    "SELECT * FROM commands WHERE command=? OR label=? "
                    "ORDER BY CASE WHEN kind='notation' THEN 0 ELSE 1 END LIMIT 1",
                    (command_id, command_id),
                ).fetchone()
            if row is None:
                folded = normalize_lookup(command_id)
                row = connection.execute(
                    "SELECT * FROM commands WHERE command_fold=? OR label_fold=? "
                    "ORDER BY CASE WHEN kind='notation' THEN 0 ELSE 1 END LIMIT 1",
                    (folded, folded),
                ).fetchone()
            return self._row_to_command(row) if row is not None else None

    def get_by_id(self, command_id: str | None) -> Command | None:
        if not command_id:
            return None
        with self.read() as connection:
            row = connection.execute("SELECT * FROM commands WHERE id=?", (command_id,)).fetchone()
            return self._row_to_command(row) if row is not None else None

    def usages_for(self, command: Command, limit: int) -> list[dict]:
        target_kind = "notation" if command.kind == "notation" else "label"
        target = command.usage_key
        with self.read() as connection:
            rows = list(
                connection.execute(
                    "SELECT target, target_kind, source_path, line, excerpt FROM usages "
                    "WHERE target_kind=? AND target=?",
                    (target_kind, target),
                )
            )
            linked = None
            if command.declaration_id:
                row = connection.execute(
                    "SELECT * FROM commands WHERE id=?",
                    (command.declaration_id,),
                ).fetchone()
                linked = self._row_to_command(row) if row is not None else None
        filtered = []
        for row in rows:
            # A label usage comes only from a citation. It may share a physical
            # line with its declaration, especially in compact structure lists.
            if (
                linked
                and row["source_path"] == linked.source_path
                and linked.line_start <= row["line"] <= linked.line_end
            ):
                continue
            filtered.append(row)
        filtered.sort(
            key=lambda row: (
                row["source_path"] == command.source_path,
                row["source_path"],
                row["line"],
            )
        )
        selected = []
        seen_paths = set()
        for row in filtered:
            if row["source_path"] not in seen_paths:
                selected.append(row)
                seen_paths.add(row["source_path"])
            if len(selected) >= limit:
                break
        if len(selected) < limit:
            for row in filtered:
                if row not in selected:
                    selected.append(row)
                if len(selected) >= limit:
                    break
        return [
            {
                "path": row["source_path"],
                "line": row["line"],
                "excerpt": row["excerpt"],
                "kind": row["target_kind"],
            }
            for row in selected[:limit]
        ]
