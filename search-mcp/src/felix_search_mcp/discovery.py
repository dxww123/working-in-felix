"""Resolve the Felix library and index locations for the current device.

The checked-in DSH bundle must keep working on every machine, so neither the
bundle nor the console script carries an absolute path: the library is resolved
from the environment at start-up.

Resolution order for the library:

1. ``--library`` on the command line;
2. ``FELIX_LIBRARY_ROOT``;
3. the ``library`` key of the per-device config file (:func:`config_path`);
4. ``<dir>/library``, ``<dir>/felix/library`` and ``<dir>/working-in-felix/library``
   for the working directory and its nearest ancestors;
5. the same candidates beside the installed package, so that a checkout whose
   sibling directory is ``working-in-felix`` works with no configuration at all.

Relative paths in the config file are resolved against the config file's own
directory, so a config file may travel with a checkout.
"""

from __future__ import annotations

import json
import os
import sys
from collections.abc import Iterator
from pathlib import Path

LIBRARY_ENV = "FELIX_LIBRARY_ROOT"
DB_ENV = "FELIX_SEARCH_DB"
CONFIG_ENV = "FELIX_SEARCH_CONFIG"
CONFIG_NAME = "config.json"

#: How many ancestor directories to walk above the working directory or package.
MAX_ANCESTORS = 5


def config_dir() -> Path:
    """Per-device configuration directory for this platform."""
    if sys.platform == "win32":
        base = os.environ.get("APPDATA")
        root = Path(base) if base else Path.home() / "AppData" / "Roaming"
        return root / "felix-search-mcp"
    if sys.platform == "darwin":
        return Path.home() / "Library" / "Application Support" / "felix-search-mcp"
    base = os.environ.get("XDG_CONFIG_HOME")
    root = Path(base) if base else Path.home() / ".config"
    return root / "felix-search-mcp"


def config_path() -> Path:
    """Path of the per-device config file; ``FELIX_SEARCH_CONFIG`` overrides it."""
    override = os.environ.get(CONFIG_ENV)
    if override:
        return Path(override).expanduser()
    return config_dir() / CONFIG_NAME


def read_config() -> dict[str, object]:
    """Read the per-device config file, tolerating a missing or malformed file."""
    try:
        text = config_path().read_text(encoding="utf-8")
    except OSError:
        return {}
    try:
        data = json.loads(text)
    except ValueError:
        return {}
    return data if isinstance(data, dict) else {}


def _config_path_value(key: str) -> Path | None:
    value = read_config().get(key)
    if not isinstance(value, str) or not value.strip():
        return None
    path = Path(value).expanduser()
    if not path.is_absolute():
        path = config_path().parent / path
    return path.resolve()


def looks_like_library(path: Path) -> bool:
    """True when ``path`` is a Felix library root rather than an arbitrary directory."""
    if not path.is_dir():
        return False
    if (path / "prelude.tex").is_file():
        return True
    try:
        return next(path.glob("*/*.tex"), None) is not None
    except OSError:
        return False


def _candidates(anchor: Path) -> Iterator[Path]:
    bases = [anchor, *list(anchor.parents)[:MAX_ANCESTORS]]
    seen: set[Path] = set()
    for base in bases:
        for name in (("library",), ("felix", "library"), ("working-in-felix", "library")):
            candidate = base.joinpath(*name)
            if candidate not in seen:
                seen.add(candidate)
                yield candidate


def discover_library(start: Path | None = None) -> tuple[Path | None, list[Path]]:
    """Return the resolved library root and every path that was checked."""
    checked: list[Path] = []

    def probe(candidate: Path) -> Path | None:
        checked.append(candidate)
        return candidate if looks_like_library(candidate) else None

    from_env = os.environ.get(LIBRARY_ENV)
    if from_env and (found := probe(Path(from_env).expanduser())):
        return found, checked

    from_config = _config_path_value("library")
    if from_config is not None and (found := probe(from_config)):
        return found, checked

    cwd = (start or Path.cwd()).resolve()
    for candidate in _candidates(cwd):
        if found := probe(candidate):
            return found, checked

    package_root = Path(__file__).resolve().parent
    for candidate in _candidates(package_root):
        if found := probe(candidate):
            return found, checked

    return None, checked


def discover_db() -> Path | None:
    """Optional index override; ``None`` keeps the per-library user cache."""
    from_env = os.environ.get(DB_ENV)
    if from_env:
        return Path(from_env).expanduser()
    return _config_path_value("db")


def missing_library_message(checked: list[Path]) -> str:
    """Actionable error text for a device where no library could be found."""
    example = '{"library": "./library"}'
    lines = [
        "No Felix library found.",
        "",
        "Set FELIX_LIBRARY_ROOT to the Felix library directory, pass --library, or write",
        f"{config_path()} as {example}.",
    ]
    if checked:
        lines.append("")
        lines.append("Checked:")
        lines.extend(f"  {path}" for path in checked[:12])
    return "\n".join(lines)
