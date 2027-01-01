import fs from 'node:fs';
import fsp from 'node:fs/promises';
import { randomUUID } from 'node:crypto';
import path from 'node:path';
import { libraryRelativePath, pathKey } from '../core/paths';
import { RenderLexicon } from '../lexicon/lexiconLoader';
import type {
  ImportVisibility,
  ParsedTexFile,
  SearchDocument,
  SearchIndexStats,
  SearchUsage,
} from './models';
import {
  linkAndEnrichDocuments,
  parseNotationMarkdown,
  parseTexModule,
  toPosixPath,
} from './parser';
import { DEFAULT_TERMINOLOGY, normalizeLookup, tokenize, type Terminology } from './text';

const CACHE_SCHEMA_VERSION = 'felix-vscode-search-v6';

export interface IndexedDocRecord {
  doc: SearchDocument;
  commandFold: string;
  commandBaseFold: string;
  labelFold: string;
  usageKeyFold: string;
  labelTokens: string[];
  nameTokens: string[];
  purposeTokens: string[];
  signatureTokens: string[];
  sectionTokens: string[];
  namespaceTokens: Set<string>;
  unionTokens: Set<string>;
}

// The complete library exceeds V8's maximum string length. Keep JSON encoding
// and decoding bounded by the largest individual module, in both directions.
async function* cacheRecords(libraryRoot: string, files: ParsedTexFile[]) {
  yield JSON.stringify({ schema: CACHE_SCHEMA_VERSION, libraryRoot, fileCount: files.length }) + '\n';
  for (const file of files) {
    yield JSON.stringify(file) + '\n';
  }
}

async function collectTexFiles(rootDir: string): Promise<string[]> {
  const results: string[] = [];
  const stack: string[] = [rootDir];
  while (stack.length > 0) {
    const dir = stack.pop()!;
    let entries: fs.Dirent[];
    try {
      entries = await fsp.readdir(dir, { withFileTypes: true });
    } catch {
      continue;
    }
    for (const entry of entries) {
      if (entry.name.startsWith('.') || entry.name === 'node_modules' || entry.name === 'target') {
        continue;
      }
      const full = path.join(dir, entry.name);
      if (entry.isDirectory()) {
        stack.push(full);
      } else if (entry.isFile() && entry.name.toLowerCase().endsWith('.tex')) {
        results.push(full);
      }
    }
  }
  results.sort();
  return results;
}

export class SearchIndexStore {
  private libraryRoot?: string;
  private cacheFilePath?: string;
  private terminology: Terminology = DEFAULT_TERMINOLOGY;

  private notationDocs: SearchDocument[] = [];
  private notationBases = new Set<string>();
  private lexicon?: RenderLexicon;
  private texFiles = new Map<string, ParsedTexFile>();

  // Built search structures
  private records: IndexedDocRecord[] = [];
  private recordById = new Map<string, IndexedDocRecord>();
  private exactCommandMap = new Map<string, number[]>();
  private exactLabelMap = new Map<string, number[]>();
  private exactBaseMap = new Map<string, number[]>();
  private invertedIndex = new Map<string, Set<number>>();
  private labelNameIndex = new Map<string, Set<number>>();
  private idfCache = new Map<string, number>();

  // Usages & import graph
  private usagesByTarget = new Map<string, SearchUsage[]>();
  private importsByModule = new Map<string, string[]>();
  private importClosureCache = new Map<string, Set<string>>();

  private stats: SearchIndexStats = {
    phase: 'empty',
    totalDocuments: 0,
    totalTexFiles: 0,
    indexedTexFiles: 0,
    totalUsages: 0,
    lastBuildMs: 0,
    fromCache: false,
  };

  private buildGeneration = 0;

  constructor(options?: { terminology?: Terminology; cacheFilePath?: string }) {
    if (options?.terminology) {
      this.terminology = options.terminology;
    }
    this.cacheFilePath = options?.cacheFilePath;
  }

  public setTerminology(terminology: Terminology): void {
    this.terminology = terminology;
    if (this.records.length > 0) {
      this.rebuildMemoryIndexes();
    }
  }

  public getStats(): SearchIndexStats {
    return { ...this.stats };
  }

  public getLibraryRoot(): string | undefined {
    return this.libraryRoot;
  }

  public getAllRecords(): readonly IndexedDocRecord[] {
    return this.records;
  }

  public directImports(relativePath: string): readonly string[] | undefined {
    return this.importsByModule.get(relativePath);
  }

  public getIndexedModules(): Array<{
    relativePath: string;
    declarationCount: number;
    declarationPreview: string[];
  }> {
    const out: Array<{
      relativePath: string;
      declarationCount: number;
      declarationPreview: string[];
    }> = [];
    for (const f of this.texFiles.values()) {
      out.push({
        relativePath: f.relativePath,
        declarationCount: f.documents.length,
        declarationPreview: f.documents.slice(0, 4).map((d) => d.label),
      });
    }
    out.sort((a, b) => a.relativePath.localeCompare(b.relativePath));
    return out;
  }

  public getRecordById(id: string | undefined): IndexedDocRecord | undefined {
    return id ? this.recordById.get(id) : undefined;
  }

  public getExactCommandIndices(folded: string): readonly number[] {
    return this.exactCommandMap.get(folded) ?? [];
  }

  public getExactLabelIndices(folded: string): readonly number[] {
    return this.exactLabelMap.get(folded) ?? [];
  }

  public getExactBaseIndices(folded: string): readonly number[] {
    return this.exactBaseMap.get(folded) ?? [];
  }

  public getPostings(token: string): ReadonlySet<number> | undefined {
    return this.invertedIndex.get(token);
  }

  public getLabelNamePostings(token: string): ReadonlySet<number> | undefined {
    return this.labelNameIndex.get(token);
  }

  public getTokenIdf(token: string): number {
    const cached = this.idfCache.get(token);
    if (cached !== undefined) {
      return cached;
    }
    const total = this.records.length;
    const freq = this.invertedIndex.get(token)?.size ?? 0;
    const val = Math.min(8.0, Math.log((total + 1) / (freq + 1)) + 1.0);
    this.idfCache.set(token, val);
    return val;
  }

  public getUsageCount(doc: SearchDocument): number {
    const targetKind: 'notation' | 'label' =
      doc.kind === 'notation' || doc.kind === 'lexicon' ? 'notation' : 'label';
    const key = `${targetKind}\x00${doc.usageKey}`;
    return this.usagesByTarget.get(key)?.length ?? 0;
  }

  /**
   * Retrieve bounded real usages for a command/declaration, prioritizing distinct modules
   * and excluding the declaring module unless needed.
   */
  public findUsages(doc: SearchDocument, limit = 5): SearchUsage[] {
    const targetKind: 'notation' | 'label' =
      doc.kind === 'notation' || doc.kind === 'lexicon' ? 'notation' : 'label';
    const key = `${targetKind}\x00${doc.usageKey}`;
    const all = this.usagesByTarget.get(key) ?? [];
    if (all.length === 0) {
      return [];
    }

    const picked: SearchUsage[] = [];
    const seenModules = new Set<string>();
    const sameModule: SearchUsage[] = [];
    const extras: SearchUsage[] = [];

    for (const u of all) {
      if (u.sourcePath === doc.sourcePath) {
        // A label use is a citation and can follow a declaration on the same line.
        if (targetKind === 'label' || u.line !== doc.lineStart) {
          sameModule.push(u);
        }
        continue;
      }
      if (!seenModules.has(u.sourcePath)) {
        seenModules.add(u.sourcePath);
        picked.push(u);
        if (picked.length >= limit) return picked;
      } else {
        extras.push(u);
      }
    }

    for (const u of extras) {
      picked.push(u);
      if (picked.length >= limit) return picked;
    }
    for (const u of sameModule) {
      picked.push(u);
      if (picked.length >= limit) return picked;
    }
    return picked;
  }

  /**
   * Compute transitive `\import{...}` closure for a library-relative POSIX path.
   */
  public getImportClosure(relativePath: string): ReadonlySet<string> {
    const rel = toPosixPath(relativePath);
    const cached = this.importClosureCache.get(rel);
    if (cached) {
      return cached;
    }
    const visited = new Set<string>();
    const stack: string[] = [rel];
    while (stack.length > 0) {
      const cur = stack.pop()!;
      if (visited.has(cur)) continue;
      visited.add(cur);
      const deps = this.importsByModule.get(cur);
      if (deps) {
        for (const dep of deps) {
          if (!visited.has(dep)) {
            stack.push(dep);
          }
        }
      }
    }
    this.importClosureCache.set(rel, visited);
    return visited;
  }

  /**
   * Determine whether `doc` is already visible in `currentFileRelPath`.
   */
  public resolveVisibility(
    doc: SearchDocument,
    currentFileRelPath?: string,
  ): ImportVisibility {
    if (!currentFileRelPath || !doc.sourcePath || doc.sourcePath === 'NOTATION.md' || doc.sourcePath === 'lexicon.tsv') {
      return 'unknown';
    }
    const current = toPosixPath(currentFileRelPath);
    const target = toPosixPath(doc.sourcePath);
    if (current === target) {
      return 'same_file';
    }
    if (target === 'prelude.tex') {
      return 'visible';
    }
    const closure = this.getImportClosure(current);
    return closure.has(target) ? 'visible' : 'not_imported';
  }

  /**
   * Build or incrementally refresh the entire index for `libraryRoot`.
   * Calls `onProgress` when Phase 1 (NOTATION.md + lexicon.tsv) is immediately ready
   * and again when full `.tex` indexing finishes.
   */
  public async buildForLibrary(
    libraryRoot: string,
    options?: {
      forceRebuild?: boolean;
      onUpdate?: (stats: SearchIndexStats) => void;
    },
  ): Promise<SearchIndexStats> {
    const gen = ++this.buildGeneration;
    const started = performance.now();
    this.libraryRoot = path.resolve(libraryRoot);

    // Make notation available before the background TeX scan finishes.
    await this.loadNotationAndLexicon(this.libraryRoot);
    if (gen !== this.buildGeneration) return this.getStats();

    // Load disk cache if available and not forceRebuild
    let fromCache = false;
    const cachedByPath = new Map<string, ParsedTexFile>();
    if (!options?.forceRebuild && this.cacheFilePath) {
      const disk = await this.readDiskCache(this.libraryRoot);
      if (disk) {
        fromCache = true;
        for (const f of disk) {
          cachedByPath.set(f.relativePath, f);
        }
      }
    }

    // Publish immediate Phase-1 index (notations + lexicon + any cached tex files)
    if (cachedByPath.size > 0) {
      this.texFiles = new Map(cachedByPath);
    } else if (options?.forceRebuild) {
      this.texFiles.clear();
    }
    this.stats = {
      ...this.stats,
      phase: 'partial',
      libraryRoot: this.libraryRoot,
      fromCache,
    };
    this.rebuildMemoryIndexes();
    options?.onUpdate?.(this.getStats());

    // Phase 2: Enumerate `.tex` files and parse only missing/changed ones in bounded batches
    const allTexPaths = await collectTexFiles(this.libraryRoot);
    if (gen !== this.buildGeneration) return this.getStats();

    const nextTexFiles = new Map<string, ParsedTexFile>();
    const toParse: Array<{ absPath: string; relPath: string; mtimeMs: number; size: number }> = [];

    const STAT_BATCH = 64;
    for (let i = 0; i < allTexPaths.length; i += STAT_BATCH) {
      if (gen !== this.buildGeneration) return this.getStats();
      const slice = allTexPaths.slice(i, i + STAT_BATCH);
      const statsArr = await Promise.all(
        slice.map(async (absPath) => {
          try {
            const st = await fsp.stat(absPath);
            return { absPath, mtimeMs: Math.floor(st.mtimeMs), size: st.size };
          } catch {
            return undefined;
          }
        }),
      );
      for (const st of statsArr) {
        if (!st) continue;
        const relPath = toPosixPath(path.relative(this.libraryRoot, st.absPath));
        const cached = cachedByPath.get(relPath);
        if (cached && cached.mtimeMs === st.mtimeMs && cached.size === st.size) {
          nextTexFiles.set(relPath, cached);
        } else {
          toParse.push({ absPath: st.absPath, relPath, mtimeMs: st.mtimeMs, size: st.size });
        }
      }
    }

    const PARSE_BATCH = 32;
    let parsedCount = nextTexFiles.size;
    for (let i = 0; i < toParse.length; i += PARSE_BATCH) {
      if (gen !== this.buildGeneration) return this.getStats();
      const slice = toParse.slice(i, i + PARSE_BATCH);
      const parsedBatch = await Promise.all(
        slice.map(async (item) => {
          try {
            const text = await fsp.readFile(item.absPath, 'utf8');
            return parseTexModule(text, item.relPath, this.notationBases, {
              mtimeMs: item.mtimeMs,
              size: item.size,
            });
          } catch {
            return undefined;
          }
        }),
      );
      for (const parsed of parsedBatch) {
        if (parsed) {
          nextTexFiles.set(parsed.relativePath, parsed);
          parsedCount++;
        }
      }
      // Yield to event loop between batches so VS Code UI stays responsive
      if (i + PARSE_BATCH < toParse.length) {
        await new Promise((resolve) => setImmediate(resolve));
      }
    }

    if (gen !== this.buildGeneration) return this.getStats();

    this.texFiles = nextTexFiles;
    const elapsed = Math.round(performance.now() - started);
    this.stats = {
      phase: 'ready',
      libraryRoot: this.libraryRoot,
      totalDocuments: 0,
      totalTexFiles: allTexPaths.length,
      indexedTexFiles: parsedCount,
      totalUsages: 0,
      lastBuildMs: elapsed,
      fromCache: fromCache && toParse.length === 0,
    };
    this.rebuildMemoryIndexes();
    options?.onUpdate?.(this.getStats());

    if (this.cacheFilePath && (toParse.length > 0 || !fromCache || nextTexFiles.size !== cachedByPath.size)) {
      await this.writeDiskCache(this.libraryRoot, Array.from(nextTexFiles.values()));
    }

    return this.getStats();
  }

  /**
   * Incrementally re-parse a single modified `.tex` file without scanning the whole library.
   */
  public async updateSingleTexFile(absPath: string): Promise<boolean> {
    if (!this.libraryRoot) return false;
    const resolved = path.resolve(absPath);
    const relPath = libraryRelativePath(this.libraryRoot, resolved);
    if (!relPath) return false;
    try {
      const [root, file] = await Promise.all([fsp.realpath(this.libraryRoot), fsp.realpath(resolved)]);
      if (!libraryRelativePath(root, file)) return this.removeSingleTexFile(resolved);
      const [st, text] = await Promise.all([fsp.stat(file), fsp.readFile(file, 'utf8')]);
      const parsed = parseTexModule(text, relPath, this.notationBases, {
        mtimeMs: Math.floor(st.mtimeMs),
        size: st.size,
      });
      this.texFiles.set(relPath, parsed);
      this.rebuildMemoryIndexes();
      return true;
    } catch {
      if (this.texFiles.delete(relPath)) {
        this.rebuildMemoryIndexes();
        return true;
      }
      return false;
    }
  }

  public removeSingleTexFile(absPath: string): boolean {
    if (!this.libraryRoot) return false;
    const relPath = libraryRelativePath(this.libraryRoot, absPath);
    if (!relPath) return false;
    if (this.texFiles.delete(relPath)) {
      this.rebuildMemoryIndexes();
      return true;
    }
    return false;
  }

  /**
   * In-memory constructor helper for unit tests (no filesystem required).
   */
  public loadInMemory(input: {
    notationMarkdown?: string;
    lexiconTsv?: string;
    texFiles?: Array<{ relativePath: string; content: string }>;
  }): SearchIndexStats {
    const started = performance.now();
    this.notationDocs = input.notationMarkdown ? parseNotationMarkdown(input.notationMarkdown) : [];
    this.notationBases = new Set(
      this.notationDocs
        .map((d) => d.commandBase)
        .filter((b) => b.startsWith('\\')),
    );
    this.lexicon = input.lexiconTsv ? RenderLexicon.parse(input.lexiconTsv, 'lexicon.tsv') : undefined;
    if (this.lexicon) {
      for (const e of this.lexicon.entries()) {
        if (['operator', 'relation', 'predicate', 'structop', 'const'].includes(e.category)) {
          this.notationBases.add(`\\${e.marker}`);
        }
      }
    }
    this.texFiles.clear();
    for (const f of input.texFiles ?? []) {
      const parsed = parseTexModule(f.content, f.relativePath, this.notationBases);
      this.texFiles.set(parsed.relativePath, parsed);
    }
    this.stats = {
      phase: 'ready',
      totalDocuments: 0,
      totalTexFiles: this.texFiles.size,
      indexedTexFiles: this.texFiles.size,
      totalUsages: 0,
      lastBuildMs: Math.round(performance.now() - started),
      fromCache: false,
    };
    this.rebuildMemoryIndexes();
    return this.getStats();
  }

  private async loadNotationAndLexicon(libraryRoot: string): Promise<void> {
    const notationPath = path.join(libraryRoot, 'NOTATION.md');
    const lexiconPath = path.join(libraryRoot, 'lexicon.tsv');

    const [notationText, lexiconText] = await Promise.all([
      fsp.readFile(notationPath, 'utf8').catch(() => undefined),
      fsp.readFile(lexiconPath, 'utf8').catch(() => undefined),
    ]);

    this.notationDocs = notationText ? parseNotationMarkdown(notationText) : [];
    this.lexicon = lexiconText ? RenderLexicon.parse(lexiconText, lexiconPath) : undefined;

    this.notationBases = new Set<string>();
    for (const d of this.notationDocs) {
      if (d.commandBase.startsWith('\\')) {
        this.notationBases.add(d.commandBase);
      }
    }
    if (this.lexicon) {
      for (const e of this.lexicon.entries()) {
        if (['operator', 'relation', 'predicate', 'structop', 'const'].includes(e.category)) {
          this.notationBases.add(`\\${e.marker}`);
        }
      }
    }
  }

  private rebuildMemoryIndexes(): void {
    const allTexDocs: SearchDocument[] = [];
    this.usagesByTarget.clear();
    this.importsByModule.clear();
    this.importClosureCache.clear();
    let totalUsages = 0;

    for (const file of this.texFiles.values()) {
      this.importsByModule.set(file.relativePath, file.imports);
      for (const doc of file.documents) {
        allTexDocs.push(doc);
      }
      for (const u of file.usages) {
        const key = `${u.targetKind}\x00${u.target}`;
        let list = this.usagesByTarget.get(key);
        if (!list) {
          list = [];
          this.usagesByTarget.set(key, list);
        }
        list.push(u);
        totalUsages++;
      }
    }

    const mergedDocs = linkAndEnrichDocuments(this.notationDocs, allTexDocs, this.lexicon);

    this.records = new Array(mergedDocs.length);
    this.recordById.clear();
    this.exactCommandMap.clear();
    this.exactLabelMap.clear();
    this.exactBaseMap.clear();
    this.invertedIndex.clear();
    this.labelNameIndex.clear();
    this.idfCache.clear();

    const addToMap = (map: Map<string, number[]>, key: string, idx: number) => {
      if (!key) return;
      let arr = map.get(key);
      if (!arr) {
        arr = [];
        map.set(key, arr);
      }
      arr.push(idx);
    };

    const addPosting = (map: Map<string, Set<number>>, token: string, idx: number) => {
      let set = map.get(token);
      if (!set) {
        set = new Set<number>();
        map.set(token, set);
      }
      set.add(idx);
    };

    for (let idx = 0; idx < mergedDocs.length; idx++) {
      const doc = mergedDocs[idx];
      const commandFold = normalizeLookup(doc.command);
      const commandBaseFold = normalizeLookup(doc.commandBase);
      const labelFold = normalizeLookup(doc.label);
      const usageKeyFold = normalizeLookup(doc.usageKey);

      const tokOpts = { dropStopwords: false, expandSynonyms: false };
      const labelTokens = tokenize(doc.label, this.terminology, tokOpts);
      const nameTokens = tokenize(`${doc.command} ${doc.usageKey}`, this.terminology, tokOpts);
      const purposeTokens = tokenize(doc.purpose, this.terminology, tokOpts);
      const signatureTokens = tokenize(doc.signature.slice(0, 4000), this.terminology, tokOpts);
      const sectionTokens = tokenize(doc.section, this.terminology, tokOpts);
      const namespaceTokens = new Set(
        tokenize(doc.namespace.replace(/\//g, ' '), this.terminology, tokOpts),
      );

      const unionTokens = new Set<string>();
      for (const t of labelTokens) {
        unionTokens.add(t);
        addPosting(this.labelNameIndex, t, idx);
      }
      for (const t of nameTokens) {
        unionTokens.add(t);
        addPosting(this.labelNameIndex, t, idx);
      }
      for (const t of purposeTokens) unionTokens.add(t);
      for (const t of signatureTokens) unionTokens.add(t);
      for (const t of sectionTokens) unionTokens.add(t);

      for (const t of unionTokens) {
        addPosting(this.invertedIndex, t, idx);
      }

      const rec: IndexedDocRecord = {
        doc,
        commandFold,
        commandBaseFold,
        labelFold,
        usageKeyFold,
        labelTokens,
        nameTokens,
        purposeTokens,
        signatureTokens,
        sectionTokens,
        namespaceTokens,
        unionTokens,
      };
      this.records[idx] = rec;
      this.recordById.set(doc.id, rec);

      addToMap(this.exactCommandMap, commandFold, idx);
      addToMap(this.exactLabelMap, labelFold, idx);
      addToMap(this.exactBaseMap, commandBaseFold, idx);
      if (usageKeyFold !== commandBaseFold) {
        addToMap(this.exactBaseMap, usageKeyFold, idx);
      }
    }

    this.stats = {
      ...this.stats,
      totalDocuments: mergedDocs.length,
      totalUsages,
    };
  }

  private async readDiskCache(libraryRoot: string): Promise<ParsedTexFile[] | undefined> {
    if (!this.cacheFilePath) return undefined;
    try {
      const handle = await fsp.open(this.cacheFilePath, 'r');
      try {
        let count: number | undefined;
        const files: ParsedTexFile[] = [];
        for await (const line of handle.readLines({ autoClose: false })) {
          const record = JSON.parse(line);
          if (count === undefined) {
            if (record?.schema !== CACHE_SCHEMA_VERSION ||
                typeof record.libraryRoot !== 'string' ||
                pathKey(record.libraryRoot) !== pathKey(libraryRoot) ||
                !Number.isSafeInteger(record.fileCount) || record.fileCount < 0) return undefined;
            count = record.fileCount;
          } else {
            if (files.length >= count || typeof record?.relativePath !== 'string' ||
                !Array.isArray(record.documents) || !Array.isArray(record.usages) ||
                !Array.isArray(record.imports)) return undefined;
            files.push(record);
          }
        }
        return files.length === count ? files : undefined;
      } finally {
        await handle.close();
      }
    } catch {
      // Cache miss or corrupt cache is harmless
    }
    return undefined;
  }

  private async writeDiskCache(libraryRoot: string, files: ParsedTexFile[]): Promise<void> {
    if (!this.cacheFilePath) return;
    const tmp = `${this.cacheFilePath}.${randomUUID()}.tmp`;
    try {
      await fsp.mkdir(path.dirname(this.cacheFilePath), { recursive: true });
      await fsp.writeFile(tmp, cacheRecords(libraryRoot, files), { encoding: 'utf8', flag: 'wx' });
      await fsp.rename(tmp, this.cacheFilePath);
    } catch {
      // The in-memory index remains usable if the cache cannot be persisted.
      await fsp.unlink(tmp).catch(() => {});
    }
  }
}
