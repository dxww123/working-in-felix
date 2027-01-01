import { PROOF_KINDS, type SearchDocument, type SearchResultItem } from './models';
import { SearchIndexStore } from './indexStore';
import { FelixSearchEngine } from './searchEngine';
import { activeDeclaration, isEscaped, readSource } from './declarationScope';

export type CompletionContext =
  | {
      kind: 'import';
      prefix: string;
      /** 0-based start column inside the line to replace (right after `{`). */
      replaceStartCol: number;
    }
  | {
      kind: 'citation';
      prefix: string;
      /** 0-based start column inside the line to replace (after `{` or last `,` + spaces). */
      replaceStartCol: number;
      /** Labels already cited earlier in the same `\auto{...}` / `\obv{...}` call. */
      alreadyCited: Set<string>;
    }
  | {
      kind: 'command';
      /** Raw typed text including the leading backslash, e.g. `\Bor` or `\博雷尔`. */
      rawPrefix: string;
      /** Normalized query to send to `FelixSearchEngine` (drops leading `\` for CJK/NL). */
      query: string;
      /** Whether the user typed CJK / non-ASCII natural language after `\`. */
      isNaturalLanguage: boolean;
      /** 0-based start column of the leading `\`. */
      replaceStartCol: number;
    };

const IMPORT_CTX_RE = /\\import\{([^}]*)$/;
const CITATION_CTX_RE = /\\(?:auto|obv)\s*\{([^}]*)$/;
const COMMAND_CTX_RE = /\\([A-Za-z0-9_\u4e00-\u9fff-]*)$/;
const HAS_NON_ASCII_RE = /[^\x00-\x7F]/;

/**
 * Inspect the current line up to the cursor position and classify the active
 * Felix completion context (`import`, `citation`, `command`, or `undefined`).
 */
export function detectCompletionContext(linePrefix: string): CompletionContext | undefined {
  // Ignore inside unescaped `%` comments
  if (isInsideTexComment(linePrefix)) {
    return undefined;
  }

  // 1. `\import{...`
  const impMatch = IMPORT_CTX_RE.exec(linePrefix);
  if (impMatch && !isEscaped(linePrefix, impMatch.index)) {
    const prefix = impMatch[1];
    return {
      kind: 'import',
      prefix,
      replaceStartCol: linePrefix.length - prefix.length,
    };
  }

  // 2. `\auto{...` or `\obv{...`
  const citeMatch = CITATION_CTX_RE.exec(linePrefix);
  if (citeMatch && !isEscaped(linePrefix, citeMatch.index)) {
    const inside = citeMatch[1];
    const parts = inside.split(',');
    const lastPart = parts[parts.length - 1] ?? '';
    const trimmedLast = lastPart.trimStart();
    const alreadyCited = new Set<string>();
    for (let i = 0; i < parts.length - 1; i++) {
      const lbl = parts[i].trim();
      if (lbl) alreadyCited.add(lbl);
    }
    return {
      kind: 'citation',
      prefix: trimmedLast,
      replaceStartCol: linePrefix.length - trimmedLast.length,
      alreadyCited,
    };
  }

  // 3. `\Command` or `\中文` (guard against escaped `\\` line break)
  const cmdMatch = COMMAND_CTX_RE.exec(linePrefix);
  if (cmdMatch) {
    const slashCol = cmdMatch.index;
    if (isEscaped(linePrefix, slashCol)) return undefined;
    const afterSlash = cmdMatch[1];
    const isNaturalLanguage = HAS_NON_ASCII_RE.test(afterSlash);
    return {
      kind: 'command',
      rawPrefix: `\\${afterSlash}`,
      query: isNaturalLanguage ? afterSlash : afterSlash ? `\\${afterSlash}` : '',
      isNaturalLanguage,
      replaceStartCol: slashCol,
    };
  }

  return undefined;
}

function isInsideTexComment(linePrefix: string): boolean {
  let cursor = linePrefix.indexOf('%');
  while (cursor !== -1) {
    if (!isEscaped(linePrefix, cursor)) return true;
    cursor = linePrefix.indexOf('%', cursor + 1);
  }
  return false;
}

export interface ModuleCompletionCandidate {
  relativePath: string;
  declarationCount: number;
  declarationPreview: string[];
  score: number;
}

/**
 * Return matching `.tex` module paths for `\import{...}` completion.
 */
export function getModuleCompletionCandidates(
  store: SearchIndexStore,
  prefix: string,
  currentFile?: string,
  limit = 40,
): ModuleCompletionCandidate[] {
  const normPrefix = prefix.trim().replace(/\\/g, '/').toLowerCase();
  const currentNorm = currentFile?.replace(/\\/g, '/').toLowerCase();
  const modules = store.getIndexedModules();
  const scored: ModuleCompletionCandidate[] = [];

  for (const mod of modules) {
    const lower = mod.relativePath.toLowerCase();
    if (currentNorm && lower === currentNorm) continue;
    if (lower === 'prelude.tex') continue;

    let score = 0;
    if (!normPrefix) {
      score = 100;
    } else if (lower.startsWith(normPrefix)) {
      score = 1000 - mod.relativePath.length;
    } else if (lower.includes(`/${normPrefix}`) || lower.includes(`-${normPrefix}`)) {
      score = 600 - mod.relativePath.length;
    } else if (lower.includes(normPrefix)) {
      score = 300 - mod.relativePath.length;
    } else {
      continue;
    }
    scored.push({
      relativePath: mod.relativePath,
      declarationCount: mod.declarationCount,
      declarationPreview: mod.declarationPreview,
      score,
    });
  }

  scored.sort((a, b) => {
    if (b.score !== a.score) return b.score - a.score;
    return a.relativePath.localeCompare(b.relativePath);
  });

  return scored.slice(0, limit);
}

/**
 * Return default command suggestions when the user just typed a bare `\`.
 * Prioritizes frequently-used `notation` / `lexicon` commands visible in the active file.
 */
export function getDefaultCommandCandidates(
  store: SearchIndexStore,
  currentFile?: string,
  limit = 25,
): SearchResultItem[] {
  const records = store.getAllRecords();
  const scored: SearchResultItem[] = [];

  for (const rec of records) {
    const doc = rec.doc;
    if (!doc.commandBase.startsWith('\\')) continue;
    if (doc.kind !== 'notation' && doc.kind !== 'lexicon') continue;
    const visibility = store.resolveVisibility(doc, currentFile);
    const usageCount = store.getUsageCount(doc);
    let score = Math.log1p(usageCount) * 100;
    if (doc.kind === 'notation') score += 80;
    if (visibility === 'visible' || visibility === 'same_file') score += 300;
    const linkedDeclaration = doc.declarationId
      ? store.getRecordById(doc.declarationId)?.doc
      : undefined;
    scored.push({
      doc,
      linkedDeclaration,
      score,
      reasons: [],
      visibility,
      usageCount,
    });
  }

  scored.sort((a, b) => b.score - a.score || a.doc.command.localeCompare(b.doc.command));
  return scored.slice(0, limit);
}

function citable(doc: SearchDocument, alreadyCited?: ReadonlySet<string>): boolean {
  return doc.kind !== 'notation' && doc.kind !== 'lexicon' && doc.kind !== 'phrase' &&
    Boolean(doc.label) && !alreadyCited?.has(doc.label);
}

/** Empty or initial-letter query. Only the live prefix can supply same-file facts. */
export function getDefaultCitationCandidates(
  store: SearchIndexStore,
  currentFile?: string,
  alreadyCited?: ReadonlySet<string>,
  limit = 25,
  local?: SearchIndexStore,
  initial = '',
): SearchResultItem[] {
  const scored: SearchResultItem[] = [];

  const add = (doc: SearchDocument, visibility: SearchResultItem['visibility']) => {
    if (initial && doc.label[0]?.toLowerCase() !== initial.toLowerCase()) return;
    const usageCount = store.getUsageCount(doc);
    let score = Math.log1p(usageCount) * 100;
    if (visibility === 'same_file') score += 250;
    else if (visibility === 'visible') score += 150;
    if (PROOF_KINDS.has(doc.kind)) score += 50;
    scored.push({
      doc,
      score,
      reasons: [],
      visibility,
      usageCount,
    });
  };
  for (const { doc } of store.getAllRecords()) {
    if (!citable(doc, alreadyCited)) continue;
    const visibility = store.resolveVisibility(doc, currentFile);
    if (!currentFile || visibility === 'visible') add(doc, visibility);
  }
  for (const { doc } of local?.getAllRecords() ?? []) {
    if (citable(doc, alreadyCited)) add(doc, 'same_file');
  }

  scored.sort((a, b) => b.score - a.score || a.doc.label.localeCompare(b.doc.label));
  return scored.slice(0, limit);
}

/** Keep one small index for the declarations before the active one. Typing
 * inside the same proof reuses that index, even before the file is saved.
 * Library search and navigation still see the complete saved module. */
export class CitationCompletions {
  private local?: { file: string; prefix: string; store: SearchIndexStore; engine: FelixSearchEngine };

  private preceding(file: string, beforeCursor: string) {
    const clean = readSource(beforeCursor).text;
    const prefix = beforeCursor.slice(0, activeDeclaration(clean).start);
    if (this.local?.file !== file || this.local.prefix !== prefix) {
      const store = new SearchIndexStore();
      store.loadInMemory({ texFiles: [{ relativePath: file, content: prefix }] });
      this.local = { file, prefix, store, engine: new FelixSearchEngine(store) };
    }
    return this.local;
  }

  candidates(
    store: SearchIndexStore, engine: FelixSearchEngine, file: string | undefined,
    beforeCursor: string, ctx: Extract<CompletionContext, { kind: 'citation' }>, limit = 25,
  ): SearchResultItem[] {
    const local = file ? this.preceding(file, beforeCursor) : undefined;
    // General search starts prefix matching at two characters.
    if (!ctx.prefix || /^[a-z0-9_]$/i.test(ctx.prefix)) {
      return getDefaultCitationCandidates(store, file, ctx.alreadyCited, limit, local?.store, ctx.prefix);
    }
    // Exclude the entire saved module before ranking. Earlier declarations
    // may have moved, been renamed or been deleted in the live buffer.
    const options = { currentFile: file, limit: limit + 10 };
    const matches = [engine.search(ctx.prefix, { ...options, excludeFile: file })];
    if (local) matches.push(local.engine.search(ctx.prefix, options));
    const results = matches.flatMap(m => m.results);
    const candidates = results.length ? results : matches.flatMap(m => m.partialResults);
    return candidates.filter(r => citable(r.doc, ctx.alreadyCited))
      .sort((a, b) => b.score - a.score)
      .slice(0, limit);
  }
}

export function buildCompletionSortText(rankIndex: number): string {
  return String(rankIndex).padStart(5, '0');
}

// NOTATION contains whole examples such as "A\subseteq B". Only arguments
// immediately attached to the matched macro belong in the inserted snippet.
const commandLists = new WeakMap<object, SearchDocument[]>();

function commandTemplates(store: SearchIndexStore): SearchDocument[] {
  const records = store.getAllRecords();
  const cached = commandLists.get(records);
  if (cached) return cached;
  const templates: SearchDocument[] = [];
  for (const { doc } of records) {
    if (doc.kind !== 'notation' && doc.kind !== 'lexicon') continue;
    const base = doc.commandBase;
    if (!base.startsWith('\\')) continue;
    const after = doc.command.slice(doc.command.indexOf(base) + base.length);
    const args = /^(?:\{[^{}]*\}|\[[^\[\]]*\])+/.exec(after)?.[0] ?? '';
    // Ignore specialized calls with nested macros in favor of their general form.
    if ((after.startsWith('{') && !args) || args.includes('{\\')) continue;
    const argNames = Array.from(args.matchAll(/\{([^{}]*)\}|\[([^\[\]]*)\]/g),
      (m, i) => (m[1] ?? m[2]).trim() || 'arg' + (i + 1));
    templates.push({ ...doc, command: base + args, argNames, bracketArgs: args.startsWith('[') });
  }
  commandLists.set(records, templates);
  return templates;
}

/** Match names before applying any result limit. The general engine ranks prose too. */
export function englishCandidates(store: SearchIndexStore, prefix: string, nearby: string,
  currentFile?: string, limit = 25): SearchResultItem[] {
  const folded = prefix.toLowerCase();
  const recent = new Set(nearby.match(/\\[A-Za-z][A-Za-z0-9_]*/g));
  const byShape = new Map<string, SearchResultItem>();
  const templates = commandTemplates(store);
  let matches = templates.filter(d => d.commandBase.toLowerCase().startsWith(folded));
  const fuzzy = !matches.length;
  if (fuzzy) {
    // Allow abbreviations such as \sbeq only after exhausting real prefixes.
    matches = templates.filter(d => {
      let n = 0;
      for (const ch of d.commandBase.toLowerCase()) {
        if (ch === folded[n] && ++n === folded.length) return true;
      }
      return false;
    });
  }
  for (const doc of matches) {
    const name = doc.commandBase;
    const tier = fuzzy ? Number(name.toLowerCase().includes(folded.slice(1))) :
      name === prefix ? 3 : name.startsWith(prefix) ? 2 : 1;
    const visibility = store.resolveVisibility(doc, currentFile);
    const usageCount = store.getUsageCount(doc);
    const score = tier * 10000 + (visibility === 'visible' || visibility === 'same_file' ? 500 : 0)
      + (recent.has(name) ? 300 : 0) + Math.min(200, Math.log1p(usageCount) * 20);
    const key = name + doc.command.slice(name.length).replace(/\{[^{}]*\}|\[[^\[\]]*\]/g, a => a[0]);
    const prev = byShape.get(key);
    if (prev && (prev.score > score || (prev.score === score && prev.doc.command.length <= doc.command.length))) continue;
    byShape.set(key, { doc, visibility, score, usageCount, reasons: [fuzzy ? 'abbreviation' : 'command-prefix'],
      linkedDeclaration: store.getRecordById(doc.declarationId)?.doc });
  }
  return [...byShape.values()].sort((a, b) => b.score - a.score ||
    a.doc.command.length - b.doc.command.length || a.doc.command.localeCompare(b.doc.command)).slice(0, limit);
}

/**
 * Build a VS Code `filterText` that always preserves the user's raw typed text
 * so VS Code's built-in fuzzy filter never hides Chinese / natural-language hits.
 */
export function buildCompletionFilterText(rawTyped: string, doc: SearchDocument): string {
  const parts = [rawTyped, doc.command, doc.commandBase, doc.label].filter(Boolean);
  return Array.from(new Set(parts)).join(' ');
}

/**
 * Compute the 0-based line index where a new `\import{...}` statement should be inserted.
 */
export function findImportInsertLine(lines: readonly string[]): {
  line: number;
  needsTrailingBlankLine: boolean;
} {
  let lastImportLine = -1;
  const scanLimit = Math.min(lines.length, 120);
  for (let i = 0; i < scanLimit; i++) {
    if (/^\s*\\import\{[^}]+\}/.test(lines[i])) {
      lastImportLine = i;
    }
  }
  if (lastImportLine >= 0) {
    return { line: lastImportLine + 1, needsTrailingBlankLine: false };
  }
  return { line: 0, needsTrailingBlankLine: true };
}
