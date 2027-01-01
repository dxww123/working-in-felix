"""Read-only parsers for Felix TeX, NOTATION.md, and lexicon.tsv.

The parsers intentionally recover public intent without executing Felix. Validation of
mathematics remains with Felix; this package indexes source and preserves locations.
"""

from __future__ import annotations

import re
from bisect import bisect_left, bisect_right
from collections.abc import Iterator
from pathlib import Path, PurePosixPath

from .models import Command, ParsedFile, Usage, stable_id
from .text import camel_to_snake, command_arity, command_base, compact, identifier_words

PROOF_KINDS = (
    "theorem",
    "proposition",
    "lemma",
    "corollary",
    "classification",
    "claim",
    "composition",
)
DECLARATION_KINDS = (
    *PROOF_KINDS,
    "definition",
    "recursive-definition",
    "abbreviation",
    "struct",
    "signature",
    "construction",
    "instance",
    "inductive",
    "datatype",
    "axiom",
)
FORMAL_TAG_RE = re.compile(
    r"\\(?P<edge>begin|end)\s*\{(?P<name>(?P<kind>" + "|".join(DECLARATION_KINDS) + r")\*?)\}"
)
LABEL = r"\s*\\label\{(?P<label>[^{}]+)\}"
HEADER_RE = re.compile(r"(?:\s*\[(?P<title>[^\]]*)\])?" + LABEL)
ITEM_RE = re.compile(r"\\item" + LABEL)
LIST_TOKEN_RE = re.compile(r"\\(?:(begin|end)\s*\{([^{}\s]+)\}|item\b)")
PROOF_RE = re.compile(r"\\begin\s*\{(?:sub)?proof\*?\}")
IMPORT_RE = re.compile(r"\\import\{([^{}]+)\}")
SECTION_RE = re.compile(r"\\(section|subsection|subsubsection)\{([^}]*)\}")
REFERENCE_RE = re.compile(r"\\(?:auto|obv)\s*\{([^{}]*)\}", re.DOTALL)
MACRO_RE = re.compile(r"\\[A-Za-z][A-Za-z0-9]*")
TEX_PATH_RE = re.compile(r"[A-Za-z0-9_./-]+\.tex")
DECLARATION_LINK = re.compile(r"\[([\w.-]+)\]\(((?:[\w ./-]|%20)+\.tex)#L[1-9]\d*\)")


def _escaped(text: str, index: int) -> bool:
    before = index
    while before and text[before - 1] == "\\":
        before -= 1
    return (index - before) % 2 == 1


def mask_tex_comments(text: str, *, invalid_offsets: list[int] | None = None) -> str:
    """Blank comments and malformed lines. Track invalid % so spans crossing them are skipped."""
    if "%" not in text:
        return text
    masked_lines = []
    offset = 0
    for line in text.splitlines(keepends=True):
        cursor = line.find("%")
        while cursor != -1 and _escaped(line, cursor):
            cursor = line.find("%", cursor + 1)
        if cursor != -1:
            if line[:cursor].strip() and invalid_offsets is not None:
                invalid_offsets.append(offset + cursor)
            width = len(line.rstrip("\r\n"))
            line = " " * width + line[width:]
        masked_lines.append(line)
        offset += len(line)
    return "".join(masked_lines)


def _declarations(text: str) -> Iterator[tuple[re.Match[str], re.Match[str], re.Match[str]]]:
    """Pair complete formal tags. Don't borrow a later declaration's closing tag."""
    opening = None
    for tag in FORMAL_TAG_RE.finditer(text):
        if _escaped(text, tag.start()):
            continue
        if tag["edge"] == "begin":
            opening = tag
            continue
        if opening and opening["name"] == tag["name"]:
            header = HEADER_RE.match(text, opening.end(), tag.start())
            if header and header["label"].strip():
                yield opening, header, tag
        opening = None


def _structure_items(text: str, start: int, end: int) -> Iterator[tuple[re.Match[str], int]]:
    """A field or law is a direct item of one of the structure's own enumerations."""
    stack: list[str] = []
    item = None
    for token in LIST_TOKEN_RE.finditer(text, start, end):
        if _escaped(text, token.start()):
            continue
        edge, name = token.groups()
        if edge == "begin":
            stack.append(name)
            continue
        if edge == "end" and (not stack or stack[-1] != name):
            return
        if len(stack) == 1 and stack[0] in ("enumerate", "enumerate*"):
            if item and text[item.end() : token.start()].strip():
                yield item, token.start()
            item = ITEM_RE.match(text, token.start(), end) if not edge else None
        if edge == "end":
            stack.pop()


def namespace_for(path: str) -> str:
    parent = str(PurePosixPath(path).parent)
    return "" if parent == "." else parent


def _line_contexts(lines: list[str]) -> list[tuple[str, str]]:
    contexts: list[tuple[str, str]] = []
    section = ""
    intro_parts: list[str] = []
    intro_text = ""
    intro_done = False
    for line in lines:
        heading = None
        if "\\section" in line or "\\subsection" in line or "\\subsubsection" in line:
            heading = SECTION_RE.search(line)
        if heading and not _escaped(line, heading.start()):
            section = compact(heading.group(2))
            intro_parts = []
            intro_text = ""
            intro_done = False
        stripped = line.strip()
        if stripped.startswith(("\\begin", "|")):
            intro_done = True
        if not stripped and intro_parts:
            intro_done = True
        if (
            section
            and not intro_done
            and stripped
            and not stripped.startswith(("%", "\\"))
            and not heading
            and not stripped.startswith("|")
        ):
            intro_parts.append(stripped)
            # Recompute only when the prose intro grows; most lines reuse the same text.
            intro_text = compact(" ".join(intro_parts), 1200)
        contexts.append((section, intro_text))
    return contexts


def parse_tex(
    path: str | Path,
    relative_path: str,
    notation_bases: set[str],
) -> ParsedFile:
    invalid_offsets: list[int] = []
    text = mask_tex_comments(
        Path(path).read_text("utf-8-sig", errors="replace"), invalid_offsets=invalid_offsets
    )

    def clean_span(start: int, end: int) -> bool:
        return not invalid_offsets or (
            bisect_left(invalid_offsets, start) == bisect_left(invalid_offsets, end)
        )

    lines = text.splitlines(keepends=True)
    contexts = _line_contexts(lines)
    imports = tuple(
        m[1]
        for m in IMPORT_RE.finditer(text)
        if not _escaped(text, m.start()) and clean_span(m.start(), m.end())
    )
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))

    def line_at(position: int) -> int:
        return min(len(lines), max(1, bisect_right(offsets, position)))

    result = ParsedFile()
    namespace = namespace_for(relative_path)

    def add_command(
        kind: str, label: str, start: int, end: int, title: str = "", purpose: str = ""
    ) -> None:
        statement = text[start:end].rstrip()
        line_start = line_at(start)
        line_end = line_at(start + len(statement) - 1)
        # Keep the full source span, but exclude an embedded proof in older files.
        for proof in PROOF_RE.finditer(statement):
            if not _escaped(statement, proof.start()):
                statement = statement[: proof.start()].rstrip()
                break
        section, intro = contexts[line_start - 1]
        purpose = purpose or ". ".join(x for x in (title, intro or section) if x)
        result.commands.append(
            Command(
                id=stable_id("d", label, relative_path),
                command=label,
                label=label,
                kind=kind,
                namespace=namespace,
                purpose=compact(purpose, 1600),
                section=section,
                signature=statement,
                source_path=relative_path,
                declared_path=relative_path,
                origin_file=relative_path,
                line_start=line_start,
                line_end=line_end,
                imports=imports,
                aliases=tuple(x for x in (title, section) if x),
                usage_key=label,
            )
        )

    for opening, header, closing in _declarations(text):
        if not clean_span(opening.start(), closing.end()):
            continue
        label = header["label"].strip()
        add_command(
            opening["kind"], label, opening.start(), closing.end(), compact(header["title"] or "")
        )
        if opening["kind"] == "struct":
            for item, end in _structure_items(text, header.end(), closing.start()):
                if item_label := item["label"].strip():
                    add_command(
                        "structure-item",
                        item_label,
                        item.start(),
                        end,
                        purpose=f"Structure {label}. {text[item.end() : end]}",
                    )

    for reference in REFERENCE_RE.finditer(text):
        if _escaped(text, reference.start()) or not clean_span(reference.start(), reference.end()):
            continue
        # A declaration's own label is not a use; references inside auto/obv are real uses.
        line = line_at(reference.start())
        excerpt = compact(text[reference.start() : reference.end()], 260)
        for label in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", reference.group(1)):
            result.usages.append(Usage(label, "label", relative_path, line, excerpt))

    if notation_bases:
        for line_no, line in enumerate(lines, 1):
            if "\\" not in line:
                continue
            excerpt = None
            for match in MACRO_RE.finditer(line):
                macro = match.group(0)
                if macro in notation_bases and not _escaped(line, match.start()):
                    if excerpt is None:
                        excerpt = compact(line, 260)
                    result.usages.append(
                        Usage(
                            macro,
                            "notation",
                            relative_path,
                            line_no,
                            excerpt,
                        )
                    )
    return result


def _best_source(command: str, candidates: list[str]) -> str:
    if not candidates:
        return ""
    if len(candidates) == 1:
        return candidates[0]
    words = set(identifier_words(command_base(command)).split())

    def score(path: str) -> tuple[int, int]:
        stem = PurePosixPath(path).stem.replace("-", "_")
        path_words = set(identifier_words(stem).split())
        return (len(words & path_words), -len(path))

    best = max(candidates, key=score)
    return best if score(best)[0] > 0 else ""


def parse_notation(path: str | Path) -> list[Command]:
    text = Path(path).read_text("utf-8", errors="replace")
    lines = text.splitlines()
    section = ""
    commands: list[Command] = []
    for index, line in enumerate(lines):
        heading = re.match(r"^##+\s+(.+?)\s*$", line)
        if heading:
            section = compact(heading.group(1))
            continue
        if not (line.strip().startswith("|") and line.strip().endswith("|")):
            continue
        raw_cells = line.strip().strip("|").split("|")
        cells = [compact(cell.strip().strip("`")) for cell in raw_cells]
        if len(cells) < 2 or re.fullmatch(r"[:\- ]+", cells[0]):
            continue
        if any(
            word in cells[0].casefold()
            for word in ("source command", "public phrase", "meaning and object")
        ):
            continue
        entries = re.findall(r"`([^`]+)`", raw_cells[0])
        if not entries:
            continue
        declared = DECLARATION_LINK.fullmatch(cells[-1])
        direct_sources = [declared[2].replace("%20", " ")] if declared else TEX_PATH_RE.findall(cells[-1])
        purpose = " | ".join(cells[1:-1] if direct_sources else cells[1:])
        for entry in entries:
            entry = compact(entry)
            base = command_base(entry)
            sources = direct_sources
            if not sources:
                # Some early NOTATION tables put source links in the following prose.
                section_paths: list[str] = []
                for following in lines[index + 1 :]:
                    if re.match(r"^##\s+", following):
                        break
                    section_paths.extend(TEX_PATH_RE.findall(following))
                inferred = _best_source(entry, list(dict.fromkeys(section_paths)))
                sources = [inferred] if inferred else []
            source_path = sources[0] if sources else ""
            if declared:
                label = declared[1]
            else:
                label = camel_to_snake(base) if base.startswith("\\") else ""
            commands.append(
                Command(
                    id=stable_id("n", entry, source_path, section),
                    command=entry,
                    label=label,
                    kind="notation" if base.startswith("\\") else "phrase",
                    namespace=namespace_for(source_path),
                    purpose=compact(purpose, 1600),
                    section=section,
                    signature=entry,
                    source_path=source_path,
                    declared_path=source_path,
                    origin_file="NOTATION.md",
                    line_start=index + 1,
                    line_end=index + 1,
                    arity=command_arity(entry),
                    aliases=(section,),
                    usage_key=base if base.startswith("\\") else (label or entry),
                )
            )
    return commands


def parse_lexicon(path: str | Path) -> dict[str, int]:
    text = Path(path).read_text("utf-8", errors="replace")
    result: dict[str, int] = {}
    for line in text.splitlines():
        cells = line.split("\t")
        if len(cells) >= 3 and cells[0] == "operator" and cells[2].isdigit():
            result[cells[1]] = int(cells[2])
    return result


def link_notations(commands: list[Command], lexicon: dict[str, int]) -> None:
    declarations = {(c.label, c.source_path): c for c in commands if c.origin_file != "NOTATION.md"}
    by_label: dict[str, list[Command]] = {}
    for declaration in declarations.values():
        by_label.setdefault(declaration.label, []).append(declaration)
    for command in commands:
        if command.origin_file != "NOTATION.md":
            continue
        command.declaration_id = None
        command.source_path = command.declared_path
        if command.label in lexicon:
            command.arity = lexicon[command.label]
        candidates = by_label.get(command.label, [])
        linked = declarations.get((command.label, command.source_path))
        if linked is None and len(candidates) == 1:
            linked = candidates[0]
        if linked is not None:
            command.declaration_id = linked.id
            # The declaration is authoritative if a definition moves between files.
            command.source_path = linked.source_path
            command.namespace = linked.namespace
