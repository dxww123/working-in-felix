"""MCP transport for exactly three read-only Felix search tools."""

from __future__ import annotations

import argparse
import logging
import os
import sys
from pathlib import Path
from typing import Annotated, Any

from mcp.server.mcpserver import MCPServer
from mcp.types import ToolAnnotations
from pydantic import Field

from . import __version__, discovery
from .search import SearchService
from .store import IndexStore

LOGGER = logging.getLogger("felix-search-mcp")
mcp = MCPServer(
    "felix-search",
    instructions=(
        "Find existing Felix commands and declarations. Start with search_commands; "
        "call get_command only for selected IDs and find_usages only when examples are needed. "
        "Results are read-only and tied to the reported source tree hash."
    ),
)
_service: SearchService | None = None


def configure(library_root: str | Path, db_path: str | Path | None = None) -> SearchService:
    global _service
    _service = SearchService(IndexStore(library_root, db_path))
    return _service


def service() -> SearchService:
    global _service
    if _service is None:
        root, checked = discovery.discover_library()
        if root is None:
            raise RuntimeError(discovery.missing_library_message(checked))
        _service = SearchService(IndexStore(root, discovery.discover_db()))
    return _service


@mcp.tool(
    name="search_commands",
    description=(
        "Search existing Felix commands, notation, natural-language phrases, and declarations. "
        "Returns compact results with id, command, purpose, kind, and source. "
        "If the query's leading concept is absent from the index, returns no results with "
        "confidence='low' and missing_core_terms instead of unrelated partial matches. "
        "Use kind='notation' for constructors/operators or a declaration kind such as 'theorem'. "
        "Use kind='structure-item' for labelled fields and laws of a structure. "
        "Namespace is a path prefix such as 'measure'. Start with limit=5. "
        "Set refresh=true after editing source files to force an immediate freshness scan. "
        "Set explain=true only when debugging the ranking."
    ),
    annotations=ToolAnnotations(readOnlyHint=True, idempotentHint=True, destructiveHint=False),
)
def search_commands(
    query: Annotated[
        str, Field(min_length=1, description="Command, label, or informal mathematical purpose")
    ],
    kind: Annotated[
        str | None, Field(description="Optional declaration kind; 'operator' aliases 'notation'")
    ] = None,
    namespace: Annotated[
        str | None, Field(description="Optional namespace/path prefix such as 'measure'")
    ] = None,
    limit: Annotated[int, Field(ge=1, le=20, description="Maximum compact results; prefer 5")] = 5,
    explain: Annotated[
        bool,
        Field(
            description="Include internal ranking score and reasons for debugging; default false"
        ),
    ] = False,
    refresh: Annotated[
        bool,
        Field(description="Force a freshness scan after editing source files; default false"),
    ] = False,
) -> dict[str, Any]:
    return service().search(
        query,
        kind=kind,
        namespace=namespace,
        limit=limit,
        explain=explain,
        refresh=refresh,
    )


@mcp.tool(
    name="get_command",
    description=(
        "Get the accurate statement, definition source, arity, purpose, and required imports "
        "for one ID returned by search_commands. An exact command or label is also accepted. "
        "Proof bodies are omitted."
    ),
    annotations=ToolAnnotations(readOnlyHint=True, idempotentHint=True, destructiveHint=False),
)
def get_command(
    command_id: Annotated[
        str, Field(min_length=1, description="Result ID, exact command, or label")
    ],
) -> dict[str, Any]:
    result = service().get(command_id)
    return result if result is not None else {"found": False, "command_id": command_id}


@mcp.tool(
    name="find_usages",
    description=(
        "Find a few source usages of one command ID. Results favor distinct modules "
        "and exclude the defining declaration. Returns short excerpts rather than whole proofs. "
        "Default limit is 3."
    ),
    annotations=ToolAnnotations(readOnlyHint=True, idempotentHint=True, destructiveHint=False),
)
def find_usages(
    command_id: Annotated[
        str, Field(min_length=1, description="Result ID, exact command, or label")
    ],
    limit: Annotated[int, Field(ge=1, le=10)] = 3,
) -> dict[str, Any]:
    result = service().find_usages(command_id, limit=limit)
    return result if result is not None else {"found": False, "command_id": command_id}


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Read-only Felix library search over MCP")
    parser.add_argument(
        "--library",
        help=(
            "Path to felix/library; defaults to FELIX_LIBRARY_ROOT, "
            "the per-device config file, or discovery"
        ),
    )
    parser.add_argument("--db", help="Index path; defaults to the per-library user cache")
    parser.add_argument(
        "--print-paths",
        action="store_true",
        help="Print the resolved library and index paths, then exit without indexing",
    )
    parser.add_argument("--transport", choices=("stdio", "streamable-http", "sse"), default="stdio")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8000)
    parser.add_argument(
        "--reindex", action="store_true", help="Force a full source rebuild before serving"
    )
    parser.add_argument("--version", action="version", version=__version__)
    return parser


def main() -> None:
    args = build_parser().parse_args()
    logging.basicConfig(stream=sys.stderr, level=os.environ.get("FELIX_SEARCH_LOG", "WARNING"))
    if args.library:
        explicit = Path(args.library).expanduser()
        if not discovery.looks_like_library(explicit):
            raise SystemExit(f"Not a Felix library root: {explicit}")
        root, checked = explicit, [explicit]
    else:
        root, checked = discovery.discover_library()
        if root is None:
            raise SystemExit(discovery.missing_library_message(checked))
    db = args.db or discovery.discover_db()
    if args.print_paths:
        resolved_db = db or IndexStore(root).db_path
        print(f"library: {root}")
        print(f"index:   {resolved_db}")
        return
    current = configure(root, db)
    stats = current.initialize(force=args.reindex)
    LOGGER.warning(
        "indexed %d commands/%d usages; changed=%d; %.1f ms",
        stats.commands,
        stats.usages,
        stats.changed_files,
        stats.index_ms,
    )
    mcp.run(transport=args.transport, host=args.host, port=args.port)


if __name__ == "__main__":
    main()
