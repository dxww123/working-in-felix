import crypto from 'node:crypto';
import path from 'node:path';
import type { LexiconEntry, RenderLexicon } from '../lexicon/lexiconLoader';
import { compileLexiconInlineSymbol } from '../lexicon/mathmlToUnicode';
import { isEscaped, readSource } from './declarationScope';
import type {
  ParsedTexFile,
  SearchDocument,
  SearchUsage,
} from './models';
import {
  camelToSnake,
  commandArity,
  commandBase,
  compactText,
  extractCommandArgs,
  identifierWords,
} from './text';

export { DECLARATION_KINDS } from './models';
export { maskTexComments } from './declarationScope';

const IMPORT_RE = /\\import\{([^{}]+)\}/g;
const SECTION_RE = /\\(?:section|subsection|subsubsection)\{([^}]*)\}/;
const REFERENCE_RE = /\\(?:auto|obv)\s*\{([^{}]*)\}/g;
const MACRO_RE = /\\[A-Za-z][A-Za-z0-9]*/g;
const TEX_PATH_RE = /[A-Za-z0-9_./-]+\.tex/g;
const DECLARATION_LINK = /^\[([\w.-]+)\]\(((?:[\w ./-]|%20)+\.tex)#L[1-9]\d*\)$/;
const LABEL_WORD_RE = /[A-Za-z_][A-Za-z0-9_]*/g;
const INLINE_NOTATION_PARA_RE = /^`(\\[A-Za-z][A-Za-z0-9]*(?:\{[^{}]*\}|\[[^\[\]]*\])*)`\s+(.+)/;

export function stableId(prefix: string, ...parts: string[]): string {
  const h = crypto.createHash('sha256');
  h.update(prefix);
  for (const part of parts) {
    h.update('\x00');
    h.update(part);
  }
  return `${prefix}_${h.digest('hex').slice(0, 16)}`;
}

export function toPosixPath(p: string): string {
  return p.replace(/\\/g, '/').replace(/^\/+/, '');
}

export function namespaceFor(relativePath: string): string {
  const posix = toPosixPath(relativePath);
  const idx = posix.lastIndexOf('/');
  return idx <= 0 ? '' : posix.slice(0, idx);
}

function buildLineContexts(lines: string[]): Array<{ section: string; intro: string }> {
  const contexts: Array<{ section: string; intro: string }> = new Array(lines.length);
  let section = '';
  let introParts: string[] = [];
  let introText = '';
  let introDone = false;

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    let headingMatch: RegExpMatchArray | null = null;
    if (line.includes('\\section') || line.includes('\\subsection') || line.includes('\\subsubsection')) {
      headingMatch = line.match(SECTION_RE);
    }
    if (headingMatch && !isEscaped(line, headingMatch.index!)) {
      section = compactText(headingMatch[1]);
      introParts = [];
      introText = '';
      introDone = false;
    }
    const stripped = line.trim();
    if (/^\\begin\b/.test(stripped) || stripped.startsWith('|')) {
      introDone = true;
    }
    if (!stripped && introParts.length > 0) {
      introDone = true;
    }
    if (
      section &&
      !introDone &&
      stripped &&
      !stripped.startsWith('%') &&
      !stripped.startsWith('\\') &&
      !headingMatch &&
      !stripped.startsWith('|')
    ) {
      introParts.push(stripped);
      introText = compactText(introParts.join(' '), 1200);
    }
    contexts[i] = { section, intro: introText };
  }
  return contexts;
}

function buildLineOffsets(text: string): number[] {
  const offsets: number[] = [0];
  for (let i = 0; i < text.length; i++) {
    if (text.charCodeAt(i) === 10 /* '\n' */) {
      offsets.push(i + 1);
    }
  }
  return offsets;
}

function lineAtOffset(offsets: number[], pos: number): number {
  let lo = 0;
  let hi = offsets.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >>> 1;
    if (offsets[mid] <= pos) {
      lo = mid + 1;
    } else {
      hi = mid - 1;
    }
  }
  return Math.max(1, Math.min(offsets.length, lo));
}

export function parseTexModule(
  rawText: string,
  relativePath: string,
  notationBases: ReadonlySet<string>,
  fileStat: { mtimeMs: number; size: number } = { mtimeMs: 0, size: rawText.length },
): ParsedTexFile {
  const rel = toPosixPath(relativePath);
  const { text, valid, declarations } = readSource(rawText);
  const lines = text.split(/\r?\n/);
  const offsets = buildLineOffsets(text);
  const contexts = buildLineContexts(lines);

  const imports: string[] = [];
  IMPORT_RE.lastIndex = 0;
  let impMatch: RegExpExecArray | null;
  while ((impMatch = IMPORT_RE.exec(text)) !== null) {
    if (isEscaped(text, impMatch.index) || !valid(impMatch.index, IMPORT_RE.lastIndex)) continue;
    const imp = toPosixPath(impMatch[1].trim());
    if (imp && !imports.includes(imp)) {
      imports.push(imp);
    }
  }

  const namespace = namespaceFor(rel);
  const documents: SearchDocument[] = [];
  const usages: SearchUsage[] = [];

  for (const { kind, label, start, end, title, structure, signature } of declarations) {
    const lineStart = lineAtOffset(offsets, start);
    const lineEnd = lineAtOffset(offsets, end - 1);
    const ctx = contexts[lineStart - 1];
    const purpose = compactText(structure
      ? `Structure ${structure}. ${title}`
      : [title, ctx.intro || ctx.section].filter(Boolean).join('. '), 1600);

    documents.push({
      id: stableId('d', label, rel),
      command: label,
      commandBase: label,
      label,
      kind,
      namespace,
      purpose,
      section: ctx.section,
      signature: signature.slice(0, 12000),
      sourcePath: rel,
      originFile: rel,
      lineStart,
      lineEnd,
      argNames: [],
      bracketArgs: false,
      imports,
      usageKey: label,
    });
  }

  // Extract `\auto{...}` and `\obv{...}` label references
  REFERENCE_RE.lastIndex = 0;
  let refMatch: RegExpExecArray | null;
  while ((refMatch = REFERENCE_RE.exec(text)) !== null) {
    if (isEscaped(text, refMatch.index) || !valid(refMatch.index, REFERENCE_RE.lastIndex)) continue;
    const line = lineAtOffset(offsets, refMatch.index);
    // Keep the claim with its citation. A bare label provides no example of
    // how to use the lemma, especially when "by" ends the previous line.
    const lead = text.slice(Math.max(0, refMatch.index - 320), refMatch.index);
    const claim = lead.slice(Math.max(lead.lastIndexOf('.') + 1, lead.lastIndexOf('\n\n') + 1))
      .replace(/^.*\\begin\s*\{(?:sub)?proof\*?\}/s, '');
    const excerpt = compactText(claim + refMatch[0]).slice(-360);
    const refLabels = refMatch[1].match(LABEL_WORD_RE);
    if (!refLabels) continue;
    for (const refLabel of refLabels) {
      usages.push({
        target: refLabel,
        targetKind: 'label',
        sourcePath: rel,
        line,
        excerpt,
      });
    }
  }

  // Extract `\Macro` notation usages
  if (notationBases.size > 0) {
    for (let i = 0; i < lines.length; i++) {
      const line = lines[i];
      if (!line.includes('\\')) continue;
      let excerpt: string | undefined;
      let seenOnLine: Set<string> | undefined;
      MACRO_RE.lastIndex = 0;
      let mMatch: RegExpExecArray | null;
      while ((mMatch = MACRO_RE.exec(line)) !== null) {
        const macro = mMatch[0];
        if (!notationBases.has(macro) || isEscaped(line, mMatch.index)) continue;
        if (!seenOnLine) seenOnLine = new Set<string>();
        if (seenOnLine.has(macro)) continue;
        seenOnLine.add(macro);
        if (excerpt === undefined) {
          excerpt = compactText(line, 240);
        }
        usages.push({
          target: macro,
          targetKind: 'notation',
          sourcePath: rel,
          line: i + 1,
          excerpt,
        });
      }
    }
  }

  return {
    relativePath: rel,
    mtimeMs: fileStat.mtimeMs,
    size: fileStat.size,
    imports,
    documents,
    usages,
  };
}

function bestSourceForCommand(command: string, candidates: string[]): string {
  if (candidates.length === 0) return '';
  if (candidates.length === 1) return candidates[0];
  const cmdWords = new Set(identifierWords(commandBase(command)).split(/\s+/).filter(Boolean));
  let bestPath = '';
  let bestOverlap = 0;
  let bestLen = Number.POSITIVE_INFINITY;

  for (const candidate of candidates) {
    const stem = path.posix.basename(candidate, '.tex').replace(/-/g, '_');
    const pathWords = new Set(identifierWords(stem).split(/\s+/).filter(Boolean));
    let overlap = 0;
    for (const w of cmdWords) {
      if (pathWords.has(w)) overlap++;
    }
    if (overlap > bestOverlap || (overlap === bestOverlap && overlap > 0 && candidate.length < bestLen)) {
      bestOverlap = overlap;
      bestLen = candidate.length;
      bestPath = candidate;
    }
  }
  return bestPath;
}

function findFollowingSectionPaths(lines: string[], startIndex: number): string[] {
  const paths: string[] = [];
  const seen = new Set<string>();
  for (let i = startIndex + 1; i < lines.length; i++) {
    if (/^##\s+/.test(lines[i])) break;
    const matches = lines[i].match(TEX_PATH_RE);
    if (!matches) continue;
    for (const m of matches) {
      const normalized = toPosixPath(m);
      if (!seen.has(normalized)) {
        seen.add(normalized);
        paths.push(normalized);
      }
    }
  }
  return paths;
}

export function parseNotationMarkdown(content: string): SearchDocument[] {
  const lines = content.split(/\r?\n/);
  let section = '';
  const docs: SearchDocument[] = [];
  const seenCommands = new Set<string>();

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const heading = line.match(/^##+\s+(.+?)\s*$/);
    if (heading) {
      section = compactText(heading[1]);
      continue;
    }

    const trimmed = line.trim();

    // 1. Markdown table rows: | `\Command{X}` | Purpose | [optional source.tex] |
    if (trimmed.startsWith('|') && trimmed.endsWith('|')) {
      const rawCells = trimmed.slice(1, -1).split('|');
      const cells = rawCells.map((c) => compactText(c.trim().replace(/^`|`$/g, '')));
      if (cells.length < 2 || /^[:\- ]+$/.test(cells[0])) {
        continue;
      }
      const firstFold = cells[0].toLowerCase();
      if (
        firstFold.includes('source command') ||
        firstFold.includes('public phrase') ||
        firstFold.includes('meaning and object')
      ) {
        continue;
      }
      const entries: string[] = [];
      const backtickRe = /`([^`]+)`/g;
      let bm: RegExpExecArray | null;
      while ((bm = backtickRe.exec(rawCells[0])) !== null) {
        entries.push(compactText(bm[1]));
      }
      if (entries.length === 0) continue;

      const last = cells[cells.length - 1];
      const declared = last.match(DECLARATION_LINK);
      const directSources = declared ? [declared[2].replace(/%20/g, ' ')] : (last.match(TEX_PATH_RE) ?? []).map(toPosixPath);
      const purposeCells = directSources.length > 0 ? cells.slice(1, -1) : cells.slice(1);
      const purpose = compactText(purposeCells.join(' | '), 1600);

      for (const entry of entries) {
        const base = commandBase(entry);
        let sourcePath = directSources[0] ?? '';
        if (!sourcePath) {
          const sectionPaths = findFollowingSectionPaths(lines, i);
          sourcePath = bestSourceForCommand(entry, sectionPaths);
        }
        const isMacro = base.startsWith('\\');
        const label = declared?.[1] ?? (isMacro ? camelToSnake(base) : '');
        const { argNames, bracketArgs } = extractCommandArgs(entry);
        const dedupKey = `${entry}\x00${sourcePath}\x00${section}`;
        if (seenCommands.has(dedupKey)) continue;
        seenCommands.add(dedupKey);

        docs.push({
          id: stableId('n', entry, sourcePath, section),
          command: entry,
          commandBase: base,
          label,
          kind: isMacro ? 'notation' : 'phrase',
          namespace: namespaceFor(sourcePath),
          purpose,
          section,
          signature: entry,
          sourcePath,
          originFile: 'NOTATION.md',
          lineStart: i + 1,
          lineEnd: i + 1,
          arity: commandArity(entry),
          argNames,
          bracketArgs,
          imports: [],
          usageKey: isMacro ? base : (label || entry),
          notationLine: i + 1,
        });
      }
      continue;
    }

    // 2. Non-table prose paragraphs starting with `` `\Command{...}` ... ``
    const inlineMatch = trimmed.match(INLINE_NOTATION_PARA_RE);
    if (inlineMatch) {
      const entry = compactText(inlineMatch[1]);
      const base = commandBase(entry);
      const paraLines = [trimmed];
      let j = i + 1;
      while (j < lines.length && lines[j].trim().length > 0 && !lines[j].trim().startsWith('#') && !lines[j].trim().startsWith('|')) {
        paraLines.push(lines[j].trim());
        j++;
      }
      const paraText = paraLines.join(' ');
      const sectionPaths = findFollowingSectionPaths(lines, i - 1);
      const sourcePath = bestSourceForCommand(entry, sectionPaths);
      const label = camelToSnake(base);
      const { argNames, bracketArgs } = extractCommandArgs(entry);
      const dedupKey = `${entry}\x00${sourcePath}\x00${section}`;
      if (!seenCommands.has(dedupKey)) {
        seenCommands.add(dedupKey);
        docs.push({
          id: stableId('n', entry, sourcePath, section),
          command: entry,
          commandBase: base,
          label,
          kind: 'notation',
          namespace: namespaceFor(sourcePath),
          purpose: compactText(paraText, 1600),
          section,
          signature: entry,
          sourcePath,
          originFile: 'NOTATION.md',
          lineStart: i + 1,
          lineEnd: j,
          arity: commandArity(entry),
          argNames,
          bracketArgs,
          imports: [],
          usageKey: base,
          notationLine: i + 1,
        });
      }
    }
  }

  return docs;
}

function lexiconDisplayForEntry(entry: LexiconEntry): {
  command: string;
  argNames: string[];
  bracketArgs: boolean;
  unicodePreview?: string;
} {
  const isStructOp = entry.category === 'structop';
  const argNames: string[] = [];
  for (let i = 1; i <= entry.arity; i++) {
    argNames.push(isStructOp && entry.arity === 1 ? 'S' : `x${i}`);
  }
  const argSuffix =
    argNames.length === 0
      ? ''
      : isStructOp
        ? argNames.map((a) => `[${a}]`).join('')
        : argNames.map((a) => `{${a}}`).join('');
  const isSymbolicCmd = ['operator', 'relation', 'relation_neg', 'predicate', 'predicate_neg', 'structop', 'const'].includes(
    entry.category,
  );
  const command = isSymbolicCmd ? `\\${entry.marker}${argSuffix}` : entry.marker;
  const compiled = compileLexiconInlineSymbol(entry);
  return {
    command,
    argNames,
    bracketArgs: isStructOp && argNames.length > 0,
    unicodePreview: compiled?.headDisplay,
  };
}

/**
 * Enrich `NOTATION.md` documents with `lexicon.tsv` arity / MathML / Unicode preview,
 * link them to authoritative `.tex` declarations, and append lexicon-only entries
 * that are not already covered by `NOTATION.md`.
 */
export function linkAndEnrichDocuments(
  notationDocs: SearchDocument[],
  texDocs: SearchDocument[],
  lexicon?: RenderLexicon,
): SearchDocument[] {
  const declByLabelPath = new Map<string, SearchDocument>();
  const declByLabel = new Map<string, SearchDocument[]>();

  for (const d of texDocs) {
    declByLabelPath.set(`${d.label}\x00${d.sourcePath}`, d);
    const list = declByLabel.get(d.label);
    if (list) list.push(d);
    else declByLabel.set(d.label, [d]);
  }

  // Build quick marker lookup from RenderLexicon
  const lexiconByMarker = new Map<string, LexiconEntry>();
  const lexiconBySnake = new Map<string, LexiconEntry>();
  if (lexicon) {
    for (const entry of lexicon.entries()) {
      const existing = lexiconByMarker.get(entry.marker);
      if (!existing || entry.category === 'operator' || entry.category === 'structop') {
        lexiconByMarker.set(entry.marker, entry);
      }
      const snake = camelToSnake(entry.marker);
      if (!lexiconBySnake.has(snake) || entry.category === 'operator' || entry.category === 'structop') {
        lexiconBySnake.set(snake, entry);
      }
    }
  }

  const coveredLexiconMarkers = new Set<string>();
  const linkedNotations: SearchDocument[] = notationDocs.map((orig) => {
    const doc: SearchDocument = { ...orig };
    const bareName = doc.commandBase.replace(/^\\+/, '');
    const lexEntry =
      lexiconByMarker.get(bareName) ??
      lexiconByMarker.get(doc.label) ??
      lexiconBySnake.get(doc.label);

    if (lexEntry) {
      // A label or snake-case link can point to a different macro, e.g. \Apply vs \apply.
      if (bareName === lexEntry.marker) coveredLexiconMarkers.add(lexEntry.marker);
      if (doc.arity === undefined) {
        doc.arity = lexEntry.arity;
      }
      doc.mathmlTemplate = lexEntry.template;
      const compiled = compileLexiconInlineSymbol(lexEntry);
      if (compiled?.headDisplay) {
        doc.unicodePreview = compiled.headDisplay;
      }
      if (lexEntry.category === 'structop' && doc.argNames.length > 0 && doc.command.includes('[')) {
        doc.bracketArgs = true;
      }
    }

    // Link to authoritative .tex declaration
    let linked = declByLabelPath.get(`${doc.label}\x00${doc.sourcePath}`);
    if (!linked && doc.label) {
      const candidates = declByLabel.get(doc.label);
      if (candidates && candidates.length === 1) {
        linked = candidates[0];
      }
    }
    if (linked) {
      doc.declarationId = linked.id;
      doc.sourcePath = linked.sourcePath;
      doc.namespace = linked.namespace;
      doc.imports = linked.imports;
    }

    return doc;
  });

  // Add lexicon-only symbols not already in NOTATION.md (e.g. `\carrier`, `\groupInv`, `\subseteq`)
  const lexiconOnlyDocs: SearchDocument[] = [];
  if (lexicon) {
    const emitted = new Set<string>();
    for (const entry of lexicon.entries()) {
      if (
        !['operator', 'relation', 'predicate', 'structop', 'const'].includes(entry.category)
      ) {
        continue;
      }
      if (coveredLexiconMarkers.has(entry.marker) || emitted.has(entry.marker)) {
        continue;
      }
      emitted.add(entry.marker);

      const { command, argNames, bracketArgs, unicodePreview } = lexiconDisplayForEntry(entry);
      const label = camelToSnake(entry.marker);
      const candidates = declByLabel.get(label);
      const linked = candidates && candidates.length === 1 ? candidates[0] : undefined;

      lexiconOnlyDocs.push({
        id: stableId('l', entry.category, entry.marker, String(entry.arity)),
        command,
        commandBase: `\\${entry.marker}`,
        label,
        kind: 'lexicon',
        namespace: linked?.namespace ?? '',
        purpose: linked?.purpose || `${entry.category} (arity ${entry.arity}) from lexicon.tsv`,
        section: linked?.section ?? `lexicon (${entry.category})`,
        signature: linked?.signature ?? command,
        sourcePath: linked?.sourcePath ?? 'lexicon.tsv',
        originFile: 'lexicon.tsv',
        lineStart: linked?.lineStart ?? entry.lineNumber,
        lineEnd: linked?.lineEnd ?? entry.lineNumber,
        arity: entry.arity,
        argNames,
        bracketArgs,
        mathmlTemplate: entry.template,
        unicodePreview,
        imports: linked?.imports ?? [],
        usageKey: `\\${entry.marker}`,
        declarationId: linked?.id,
      });
    }
  }

  return [...linkedNotations, ...texDocs, ...lexiconOnlyDocs];
}
