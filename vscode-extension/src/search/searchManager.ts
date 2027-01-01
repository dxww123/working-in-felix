import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import * as vscode from 'vscode';
import { findFelixLibraryRoot } from '../runtime/workspaceResolver';
import type {
  SearchDocument,
  SearchFilterOptions,
  SearchIndexStats,
  SearchResponse,
  SearchUsage,
} from './models';
import { libraryRelativePath, pathKey } from '../core/paths';
import { SearchIndexStore } from './indexStore';
import { FelixSearchEngine } from './searchEngine';
import { Terminology } from './text';

interface ManagedLibraryIndex {
  libraryRoot: string;
  store: SearchIndexStore;
  engine: FelixSearchEngine;
  buildPromise?: Promise<SearchIndexStats>;
  watchers: vscode.Disposable[];
  pendingTexUpdates: Set<string>;
  flushTimer?: NodeJS.Timeout;
}

export class FelixSearchManager implements vscode.Disposable {
  private readonly libraries = new Map<string, ManagedLibraryIndex>();
  private terminology: Terminology;
  private readonly didUpdateEmitter = new vscode.EventEmitter<SearchIndexStats>();
  public readonly onDidUpdateIndex = this.didUpdateEmitter.event;

  constructor(
    private readonly context: vscode.ExtensionContext,
    private readonly output: vscode.OutputChannel,
  ) {
    this.terminology = this.buildTerminologyFromConfig();
  }

  public syncConfig(): void {
    this.terminology = this.buildTerminologyFromConfig();
    for (const entry of this.libraries.values()) {
      entry.engine.setTerminology(this.terminology);
    }
  }

  public resolveActiveLibraryRoot(): { libraryRoot?: string; activeRelPath?: string } {
    const editor = vscode.window.activeTextEditor;
    if (editor && editor.document.uri.scheme === 'file') {
      const { libraryRoot } = findFelixLibraryRoot(editor.document.fileName);
      if (libraryRoot) {
        const rel = libraryRelativePath(libraryRoot, editor.document.fileName);
        return { libraryRoot, activeRelPath: rel };
      }
    }
    for (const folder of vscode.workspace.workspaceFolders ?? []) {
      const folderPath = folder.uri.fsPath;
      const directLex = path.join(folderPath, 'lexicon.tsv');
      const directPrelude = path.join(folderPath, 'prelude.tex');
      const nestedLib = path.join(folderPath, 'library');
      if (fs.existsSync(directLex) || fs.existsSync(directPrelude)) {
        return { libraryRoot: folderPath };
      }
      if (
        fs.existsSync(path.join(nestedLib, 'lexicon.tsv')) ||
        fs.existsSync(path.join(nestedLib, 'prelude.tex'))
      ) {
        return { libraryRoot: nestedLib };
      }
    }
    return {};
  }

  public async ensureIndexed(
    libraryRoot: string,
    forceRebuild = false,
  ): Promise<ManagedLibraryIndex> {
    const normalized = path.resolve(libraryRoot);
    const key = pathKey(normalized);
    let entry = this.libraries.get(key);

    if (!entry) {
      const wsHash = crypto.createHash('sha256').update(key).digest('hex').slice(0, 12);
      const cacheFilePath = path.join(
        this.context.globalStorageUri.fsPath,
        'search-cache',
        `${wsHash}.jsonl`,
      );
      const store = new SearchIndexStore({
        terminology: this.terminology,
        cacheFilePath,
      });
      const engine = new FelixSearchEngine(store, this.terminology);
      entry = {
        libraryRoot: normalized,
        store,
        engine,
        watchers: [],
        pendingTexUpdates: new Set<string>(),
      };
      this.libraries.set(key, entry);
      this.attachWatchers(entry);
    }

    if (forceRebuild || !entry.buildPromise) {
      this.output.appendLine(
        `[search] ${forceRebuild ? 'Rebuilding' : 'Indexing'} Felix library: ${normalized}`,
      );
      entry.buildPromise = entry.store
        .buildForLibrary(normalized, {
          forceRebuild,
          onUpdate: (stats) => {
            if (stats.phase === 'ready') {
              this.output.appendLine(
                `[search] Index ready: ${stats.totalDocuments} docs, ${stats.indexedTexFiles} .tex files, ${stats.totalUsages} usages in ${stats.lastBuildMs}ms (cache=${stats.fromCache})`,
              );
            }
            this.didUpdateEmitter.fire(stats);
          },
        })
        .catch((err) => {
          this.output.appendLine(`[search] Index build error: ${String(err)}`);
          return entry!.store.getStats();
        });
    }

    return entry;
  }

  public getLoadedIndex(libraryRoot: string): ManagedLibraryIndex | undefined {
    return this.libraries.get(pathKey(libraryRoot));
  }

  public search(
    rawQuery: string,
    options?: SearchFilterOptions,
  ): { response?: SearchResponse; libraryRoot?: string } {
    const { libraryRoot, activeRelPath } = this.resolveActiveLibraryRoot();
    if (!libraryRoot) {
      return {};
    }
    const entry = this.getLoadedIndex(libraryRoot);
    if (!entry) {
      void this.ensureIndexed(libraryRoot);
      return { libraryRoot };
    }
    const maxResults = vscode.workspace
      .getConfiguration('felix')
      .get<number>('search.maxResults', 20);
    const response = entry.engine.search(rawQuery, {
      limit: maxResults,
      currentFile: activeRelPath,
      ...options,
    });
    return { response, libraryRoot };
  }

  public getStatsForActiveLibrary(): SearchIndexStats | undefined {
    const { libraryRoot } = this.resolveActiveLibraryRoot();
    if (!libraryRoot) return undefined;
    return this.getLoadedIndex(libraryRoot)?.store.getStats();
  }

  public findUsagesForActiveLibrary(doc: SearchDocument, limit = 5): SearchUsage[] {
    const { libraryRoot } = this.resolveActiveLibraryRoot();
    if (!libraryRoot) return [];
    return this.getLoadedIndex(libraryRoot)?.store.findUsages(doc, limit) ?? [];
  }

  public getStoreForActiveLibrary(): SearchIndexStore | undefined {
    const { libraryRoot } = this.resolveActiveLibraryRoot();
    if (!libraryRoot) return undefined;
    return this.getLoadedIndex(libraryRoot)?.store;
  }

  public async rebuildActiveLibrary(): Promise<SearchIndexStats | undefined> {
    const { libraryRoot } = this.resolveActiveLibraryRoot();
    if (!libraryRoot) return undefined;
    const entry = await this.ensureIndexed(libraryRoot, true);
    return await entry.buildPromise;
  }

  private attachWatchers(entry: ManagedLibraryIndex): void {
    const base = entry.libraryRoot;

    // Watch NOTATION.md and lexicon.tsv for full rebuild
    const metaWatcher = vscode.workspace.createFileSystemWatcher(
      new vscode.RelativePattern(base, '{NOTATION.md,lexicon.tsv}'),
    );
    const triggerFullRebuild = () => {
      void this.ensureIndexed(base, true);
    };
    metaWatcher.onDidChange(triggerFullRebuild);
    metaWatcher.onDidCreate(triggerFullRebuild);
    metaWatcher.onDidDelete(triggerFullRebuild);

    // Watch **/*.tex for incremental single-file refresh
    const texWatcher = vscode.workspace.createFileSystemWatcher(
      new vscode.RelativePattern(base, '**/*.tex'),
    );
    const scheduleTexUpdate = (uri: vscode.Uri) => {
      entry.pendingTexUpdates.add(uri.fsPath);
      if (entry.flushTimer) clearTimeout(entry.flushTimer);
      entry.flushTimer = setTimeout(() => {
        entry.flushTimer = undefined;
        const paths = Array.from(entry.pendingTexUpdates);
        entry.pendingTexUpdates.clear();
        void (async () => {
          let changed = false;
          for (const p of paths) {
            if (await entry.store.updateSingleTexFile(p)) {
              changed = true;
            }
          }
          if (changed) {
            this.didUpdateEmitter.fire(entry.store.getStats());
          }
        })();
      }, 300);
    };
    texWatcher.onDidChange(scheduleTexUpdate);
    texWatcher.onDidCreate(scheduleTexUpdate);
    texWatcher.onDidDelete((uri) => {
      if (entry.store.removeSingleTexFile(uri.fsPath)) {
        this.didUpdateEmitter.fire(entry.store.getStats());
      }
    });

    entry.watchers.push(metaWatcher, texWatcher);
  }

  private buildTerminologyFromConfig(): Terminology {
    const extra = vscode.workspace
      .getConfiguration('felix')
      .get<Record<string, string[]>>('search.customSynonyms', {});
    return new Terminology(extra);
  }

  public dispose(): void {
    for (const entry of this.libraries.values()) {
      if (entry.flushTimer) clearTimeout(entry.flushTimer);
      for (const w of entry.watchers) {
        w.dispose();
      }
    }
    this.libraries.clear();
    this.didUpdateEmitter.dispose();
  }
}
