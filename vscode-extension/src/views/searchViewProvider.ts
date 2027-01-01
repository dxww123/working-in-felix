import crypto from 'node:crypto';
import * as vscode from 'vscode';
import { escapeHtml, renderSourceLists } from '../preview/mathmlRenderer';
import { parseLexiconTemplate } from '../lexicon/lexiconLoader';
import { PROOF_KINDS } from '../search/models';
import type {
  KindFilterGroup,
  SearchDocument,
  SearchIndexStats,
  SearchResponse,
  SearchResultItem,
} from '../search/models';
import type { FelixSearchManager } from '../search/searchManager';
import {
  ensureImportInEditor,
  insertCommandIntoActiveEditor,
  revealSearchLocation,
} from '../search/editorActions';

function renderSafeMathmlPreview(doc: SearchDocument): string | undefined {
  if (!doc.mathmlTemplate) return undefined;
  const arity = doc.arity ?? doc.argNames.length;
  const parsed = parseLexiconTemplate(doc.mathmlTemplate, Math.max(0, arity));
  if (!parsed) return undefined;
  let inner = '';
  for (const piece of parsed.pieces) {
    if (piece.kind === 'lit') {
      // Defensive strip of script/event attributes just in case
      inner += piece.text.replace(/<\s*\/?\s*script\b[^>]*>/gi, '');
    } else {
      const arg = doc.argNames[piece.index] ?? `x${piece.index + 1}`;
      inner += `<mi>${escapeHtml(arg)}</mi>`;
    }
  }
  if (!inner.trim()) return undefined;
  return `<math display="inline" xmlns="http://www.w3.org/1998/Math/MathML">${inner}</math>`;
}

interface SerializedResultCard {
  id: string;
  command: string;
  commandBase: string;
  kind: string;
  namespace: string;
  purpose: string;
  sourcePath: string;
  lineStart: number;
  visibility: SearchResultItem['visibility'];
  usageCount: number;
  reasons: string[];
  unicodePreview?: string;
  mathmlHtml?: string;
  isProofKind: boolean;
  canImport: boolean;
  hasLocation: boolean;
}

function serializeResult(item: SearchResultItem): SerializedResultCard {
  const { doc, linkedDeclaration, visibility, usageCount, reasons } = item;
  const targetDoc = linkedDeclaration ?? doc;
  const sourcePath = targetDoc.sourcePath || doc.sourcePath;
  const lineStart = targetDoc.lineStart || doc.lineStart;
  return {
    id: doc.id,
    command: doc.command,
    commandBase: doc.commandBase,
    kind: doc.kind,
    namespace: doc.namespace,
    purpose: doc.purpose,
    sourcePath,
    lineStart,
    visibility,
    usageCount,
    reasons,
    unicodePreview: doc.unicodePreview,
    mathmlHtml: renderSafeMathmlPreview(doc),
    isProofKind: PROOF_KINDS.has(doc.kind),
    canImport: visibility === 'not_imported' && sourcePath.endsWith('.tex'),
    hasLocation: Boolean(sourcePath),
  };
}

export class FelixSearchViewProvider implements vscode.WebviewViewProvider, vscode.Disposable {
  public static readonly viewType = 'felix.searchView';

  private view?: vscode.WebviewView;
  private lastQuery = '';
  private lastKindGroup: KindFilterGroup = 'all';
  private lastImportedOnly = false;
  private lastResultsById = new Map<string, SearchResultItem>();
  private lastLibraryRoot?: string;
  private pendingInitialQuery?: string;
  private readonly disposables: vscode.Disposable[] = [];

  constructor(private readonly searchManager: FelixSearchManager) {
    this.disposables.push(
      this.searchManager.onDidUpdateIndex((stats) => {
        this.postStats(stats);
        if (this.lastQuery.trim().length > 0) {
          this.runAndPostSearch();
        }
      }),
    );
  }

  public dispose(): void {
    for (const d of this.disposables) d.dispose();
  }

  public resolveWebviewView(webviewView: vscode.WebviewView): void {
    this.view = webviewView;
    webviewView.webview.options = {
      enableScripts: true,
    };

    webviewView.webview.onDidReceiveMessage(async (msg) => {
      if (!msg || typeof msg !== 'object') return;

      if (msg.type === 'ready') {
        const { libraryRoot } = this.searchManager.resolveActiveLibraryRoot();
        this.lastLibraryRoot = libraryRoot;
        if (libraryRoot) {
          void this.searchManager.ensureIndexed(libraryRoot);
        }
        const stats = this.searchManager.getStatsForActiveLibrary();
        if (stats) this.postStats(stats);
        if (this.pendingInitialQuery !== undefined) {
          const q = this.pendingInitialQuery;
          this.pendingInitialQuery = undefined;
          this.lastQuery = q;
          void this.view?.webview.postMessage({ type: 'setQuery', query: q });
          this.runAndPostSearch();
        } else if (this.lastQuery) {
          this.runAndPostSearch();
        }
        return;
      }

      if (msg.type === 'search') {
        this.lastQuery = typeof msg.query === 'string' ? msg.query : '';
        this.lastKindGroup =
          msg.kindGroup === 'notation' || msg.kindGroup === 'def' || msg.kindGroup === 'thm'
            ? msg.kindGroup
            : 'all';
        this.lastImportedOnly = Boolean(msg.importedOnly);
        this.runAndPostSearch();
        return;
      }

      if (msg.type === 'rebuildIndex') {
        await this.searchManager.rebuildActiveLibrary();
        this.runAndPostSearch();
        return;
      }

      if (msg.type === 'loadDetails' && typeof msg.id === 'string') {
        const item = this.lastResultsById.get(msg.id);
        if (!item) return;
        const target = item.linkedDeclaration ?? item.doc;
        const statement = target.signature || item.doc.signature || '';
        const usages = this.searchManager.findUsagesForActiveLibrary(item.doc, 5);
        void this.view?.webview.postMessage({
          type: 'details',
          id: msg.id,
          statementHtml: renderSourceLists(statement) ?? escapeHtml(statement),
          arity: item.doc.arity,
          section: target.section || item.doc.section,
          imports: target.imports.slice(0, 12),
          notationLine: item.doc.notationLine,
          usages,
        });
        return;
      }

      if (msg.type === 'insert' && typeof msg.id === 'string') {
        const item = this.lastResultsById.get(msg.id);
        if (!item) return;
        await insertCommandIntoActiveEditor(item.doc, {
          store: this.searchManager.getStoreForActiveLibrary(),
          libraryRoot: this.lastLibraryRoot,
          asCitation: Boolean(msg.asCitation),
        });
        this.refreshVisibility();
        return;
      }

      if (msg.type === 'addImport' && typeof msg.id === 'string') {
        const item = this.lastResultsById.get(msg.id);
        if (!item || !this.lastLibraryRoot) return;
        const target = item.linkedDeclaration ?? item.doc;
        const srcPath = target.sourcePath || item.doc.sourcePath;
        if (srcPath) {
          await ensureImportInEditor(
            vscode.window.activeTextEditor,
            srcPath,
            this.lastLibraryRoot,
            this.searchManager.getStoreForActiveLibrary(),
          );
          // Re-parse active doc quickly or refresh badges
          const active = vscode.window.activeTextEditor;
          if (active && active.document.uri.scheme === 'file') {
            void this.searchManager
              .getStoreForActiveLibrary()
              ?.updateSingleTexFile(active.document.fileName);
          }
          this.refreshVisibility();
        }
        return;
      }

      if (msg.type === 'copy' && typeof msg.id === 'string') {
        const item = this.lastResultsById.get(msg.id);
        if (!item) return;
        await vscode.env.clipboard.writeText(item.doc.command);
        vscode.window.setStatusBarMessage(`Felix: Copied '${item.doc.command}'`, 2000);
        return;
      }

      if (msg.type === 'goToDef' && typeof msg.id === 'string') {
        const item = this.lastResultsById.get(msg.id);
        if (!item || !this.lastLibraryRoot) return;
        const target = item.linkedDeclaration ?? item.doc;
        const srcPath = target.sourcePath || item.doc.sourcePath;
        const line = target.lineStart || item.doc.lineStart;
        if (srcPath) {
          await revealSearchLocation(this.lastLibraryRoot, srcPath, line, 1);
        }
        return;
      }

      if (msg.type === 'openLocation' && typeof msg.path === 'string') {
        if (!this.lastLibraryRoot) return;
        await revealSearchLocation(
          this.lastLibraryRoot,
          msg.path,
          typeof msg.line === 'number' ? msg.line : 1,
          1,
        );
      }
    });

    webviewView.webview.html = this.buildShellHtml();
  }

  /**
   * Focus the sidebar view and optionally pre-fill & execute a search query.
   */
  public async focusWithQuery(query?: string): Promise<void> {
    if (query !== undefined) {
      this.pendingInitialQuery = query;
      this.lastQuery = query;
    }
    await vscode.commands.executeCommand('felix.searchView.focus');
    if (this.view && query !== undefined) {
      this.pendingInitialQuery = undefined;
      void this.view.webview.postMessage({ type: 'setQuery', query, focus: true });
      this.runAndPostSearch();
    }
  }

  /**
   * Refresh `Imported` / `Needs \import` badges when the active `.tex` editor changes.
   */
  public refreshVisibility(): void {
    if (!this.view || !this.lastQuery.trim()) return;
    this.runAndPostSearch();
  }

  private postStats(stats: SearchIndexStats): void {
    void this.view?.webview.postMessage({ type: 'stats', stats });
  }

  private runAndPostSearch(): void {
    if (!this.view) return;
    const { response, libraryRoot } = this.searchManager.search(this.lastQuery, {
      kindGroup: this.lastKindGroup,
      importedOnly: this.lastImportedOnly,
    });
    this.lastLibraryRoot = libraryRoot;

    if (!libraryRoot) {
      void this.view.webview.postMessage({
        type: 'noLibrary',
      });
      return;
    }

    if (!response) {
      void this.view.webview.postMessage({
        type: 'indexing',
      });
      return;
    }

    this.postSearchResponse(response);
  }

  private postSearchResponse(response: SearchResponse): void {
    this.lastResultsById.clear();
    for (const r of response.results) this.lastResultsById.set(r.doc.id, r);
    for (const r of response.partialResults) this.lastResultsById.set(r.doc.id, r);

    void this.view?.webview.postMessage({
      type: 'results',
      query: response.query,
      effectiveQuery: response.effectiveQuery,
      confidence: response.confidence,
      missingCoreTerms: response.missingCoreTerms,
      timingMs: response.timingMs,
      stats: response.stats,
      results: response.results.map(serializeResult),
      partialResults: response.partialResults.map(serializeResult),
    });
  }

  private buildShellHtml(): string {
    const nonce = crypto.randomBytes(16).toString('hex');
    return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'nonce-${nonce}';" />
<style>
  * { box-sizing: border-box; }
  body {
    font-family: var(--vscode-font-family);
    font-size: var(--vscode-font-size);
    color: var(--vscode-foreground);
    padding: 8px 10px 16px;
    margin: 0;
    line-height: 1.45;
  }
  .search-bar {
    display: flex;
    gap: 5px;
    margin-bottom: 7px;
  }
  .search-input {
    flex: 1;
    min-width: 0;
    background: var(--vscode-input-background);
    color: var(--vscode-input-foreground);
    border: 1px solid var(--vscode-input-border, var(--vscode-panel-border));
    border-radius: 3px;
    padding: 5px 8px;
    font-family: inherit;
    font-size: 12px;
    outline: none;
  }
  .search-input:focus {
    border-color: var(--vscode-focusBorder);
  }
  .chips {
    display: flex;
    flex-wrap: wrap;
    gap: 4px;
    margin-bottom: 7px;
  }
  .chip {
    background: var(--vscode-editorWidget-background);
    color: var(--vscode-foreground);
    border: 1px solid var(--vscode-panel-border);
    border-radius: 999px;
    padding: 2px 8px;
    font-size: 11px;
    cursor: pointer;
    opacity: 0.85;
  }
  .chip:hover { opacity: 1; }
  .chip.active {
    background: var(--vscode-button-background);
    color: var(--vscode-button-foreground);
    border-color: transparent;
    opacity: 1;
  }
  .status-row {
    display: flex;
    justify-content: space-between;
    align-items: center;
    font-size: 11px;
    opacity: 0.72;
    margin-bottom: 8px;
    gap: 6px;
  }
  .banner-warn {
    background: rgba(251, 191, 36, 0.14);
    border-left: 3px solid #fbbf24;
    padding: 6px 8px;
    border-radius: 3px;
    font-size: 11.5px;
    margin-bottom: 8px;
  }
  .card {
    background: var(--vscode-editorWidget-background);
    border: 1px solid var(--vscode-panel-border);
    border-radius: 5px;
    padding: 8px 9px;
    margin-bottom: 8px;
  }
  .card-head {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 6px;
    margin-bottom: 4px;
  }
  .cmd-code {
    font-family: var(--vscode-editor-font-family);
    font-size: 12.5px;
    font-weight: 600;
    word-break: break-all;
  }
  .math-preview {
    display: inline-flex;
    align-items: center;
    padding: 1px 6px;
    border-radius: 3px;
    background: var(--vscode-textCodeBlock-background);
    font-size: 13px;
  }
  .pill {
    display: inline-block;
    padding: 1px 6px;
    border-radius: 999px;
    font-size: 10px;
    font-weight: 600;
    letter-spacing: 0.02em;
  }
  .pill-kind { background: var(--vscode-badge-background); color: var(--vscode-badge-foreground); }
  .pill-ok { background: rgba(34, 197, 94, 0.18); color: #4ade80; }
  .pill-warn { background: rgba(251, 191, 36, 0.18); color: #fbbf24; }
  .pill-same { background: rgba(96, 165, 250, 0.18); color: #60a5fa; }
  .purpose {
    font-size: 12px;
    opacity: 0.92;
    margin: 3px 0 5px;
    word-break: break-word;
  }
  .meta-row {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 6px;
    font-size: 11px;
    opacity: 0.78;
    margin-bottom: 6px;
  }
  a.loc {
    color: var(--vscode-textLink-foreground);
    cursor: pointer;
    text-decoration: underline;
    font-family: var(--vscode-editor-font-family);
    font-size: 11px;
    word-break: break-all;
  }
  .actions {
    display: flex;
    flex-wrap: wrap;
    gap: 5px;
  }
  button {
    background: var(--vscode-button-secondaryBackground);
    color: var(--vscode-button-secondaryForeground);
    border: none;
    border-radius: 3px;
    padding: 3px 8px;
    font-size: 11px;
    cursor: pointer;
  }
  button.primary {
    background: var(--vscode-button-background);
    color: var(--vscode-button-foreground);
  }
  button:hover { opacity: 0.9; }
  .details-box {
    margin-top: 8px;
    padding-top: 7px;
    border-top: 1px solid var(--vscode-panel-border);
    font-size: 11.5px;
  }
  .stmt-box {
    font-family: var(--vscode-editor-font-family);
    font-size: 11.5px;
    background: var(--vscode-textCodeBlock-background);
    padding: 6px 8px;
    border-radius: 3px;
    white-space: pre-wrap;
    word-break: break-word;
    max-height: 220px;
    overflow-y: auto;
    margin: 4px 0 8px;
  }
  .stmt-box .flx-conjuncts { margin: .3em 0; padding-inline-start: 1.75em; white-space: normal; }
  .stmt-box li + li { margin-top: .25em; }
  .stmt-box ol ol { list-style-type: lower-alpha; }
  .usage-item {
    border-left: 2px solid var(--vscode-textLink-foreground);
    padding-left: 7px;
    margin: 5px 0;
  }
  .usage-excerpt {
    font-family: var(--vscode-editor-font-family);
    font-size: 11px;
    opacity: 0.88;
    word-break: break-word;
  }
  .empty {
    font-size: 12px;
    opacity: 0.78;
    padding: 8px 2px;
  }
  .examples {
    display: flex;
    flex-wrap: wrap;
    gap: 5px;
    margin-top: 8px;
  }
  .example-btn {
    font-size: 11px;
    padding: 2px 7px;
    border-radius: 3px;
    background: var(--vscode-editorWidget-background);
    border: 1px solid var(--vscode-panel-border);
    color: var(--vscode-textLink-foreground);
    cursor: pointer;
  }
</style>
</head>
<body>
  <div class="search-bar">
    <input id="q" class="search-input" type="search" placeholder="中英文搜索命令/定理 (如：博雷尔σ代数、op:、thm:、@measure)" autocomplete="off" />
    <button id="clearBtn" title="Clear">✕</button>
  </div>
  <div class="chips" id="chips">
    <button class="chip active" data-kind="all">All</button>
    <button class="chip" data-kind="notation">Notation</button>
    <button class="chip" data-kind="def">Definition</button>
    <button class="chip" data-kind="thm">Theorem</button>
    <button class="chip" id="importedChip" data-toggle="imported">Imported only</button>
  </div>
  <div class="status-row">
    <span id="statusText">Loading index…</span>
    <span id="timingText"></span>
  </div>
  <div id="results"></div>

<script nonce="${nonce}">
  const vscode = acquireVsCodeApi();
  const qInput = document.getElementById('q');
  const clearBtn = document.getElementById('clearBtn');
  const chipsEl = document.getElementById('chips');
  const importedChip = document.getElementById('importedChip');
  const statusText = document.getElementById('statusText');
  const timingText = document.getElementById('timingText');
  const resultsEl = document.getElementById('results');

  let kindGroup = 'all';
  let importedOnly = false;
  let debounceTimer = null;
  const openDetails = new Set();

  function esc(s) {
    return String(s ?? '')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#39;');
  }

  function sendSearch() {
    vscode.postMessage({
      type: 'search',
      query: qInput.value,
      kindGroup,
      importedOnly,
    });
  }

  function scheduleSearch() {
    if (debounceTimer) clearTimeout(debounceTimer);
    debounceTimer = setTimeout(sendSearch, 45);
  }

  qInput.addEventListener('input', scheduleSearch);
  qInput.addEventListener('keydown', (ev) => {
    if (ev.key === 'Escape') {
      qInput.value = '';
      sendSearch();
    }
  });
  clearBtn.addEventListener('click', () => {
    qInput.value = '';
    qInput.focus();
    sendSearch();
  });

  chipsEl.addEventListener('click', (ev) => {
    const btn = ev.target.closest('button');
    if (!btn) return;
    if (btn.dataset.toggle === 'imported') {
      importedOnly = !importedOnly;
      importedChip.classList.toggle('active', importedOnly);
      sendSearch();
      return;
    }
    if (btn.dataset.kind) {
      kindGroup = btn.dataset.kind;
      for (const c of chipsEl.querySelectorAll('[data-kind]')) {
        c.classList.toggle('active', c.dataset.kind === kindGroup);
      }
      sendSearch();
    }
  });

  function renderEmptyPrompt() {
    resultsEl.innerHTML =
      '<div class="empty">' +
      '<div>输入中文或英文自然语言，或直接输入 <code>\\\\command</code> / 定理标签名搜索数学库。</div>' +
      '<div style="margin-top:4px;opacity:0.8;">支持前缀过滤：<code>op:</code> 记号 · <code>def:</code> 定义 · <code>thm:</code> 定理 · <code>@measure</code> 目录 · <code>imported:</code> 仅已导入</div>' +
      '<div class="examples">' +
      '<button class="example-btn" data-example="构造拓扑空间的博雷尔σ代数">构造拓扑空间的博雷尔σ代数</button>' +
      '<button class="example-btn" data-example="主理想整环">主理想整环</button>' +
      '<button class="example-btn" data-example="自然数余数">自然数余数</button>' +
      '<button class="example-btn" data-example="fraction field">fraction field</button>' +
      '<button class="example-btn" data-example="thm: finite product">thm: finite product</button>' +
      '</div></div>';
  }

  function renderCard(r) {
    let visBadge = '';
    if (r.visibility === 'visible') {
      visBadge = '<span class="pill pill-ok">Imported</span>';
    } else if (r.visibility === 'not_imported') {
      visBadge = '<span class="pill pill-warn">Needs \\\\import</span>';
    } else if (r.visibility === 'same_file') {
      visBadge = '<span class="pill pill-same">Current file</span>';
    }

    const preview = r.mathmlHtml
      ? '<span class="math-preview">' + r.mathmlHtml + '</span>'
      : r.unicodePreview
        ? '<span class="math-preview">' + esc(r.unicodePreview) + '</span>'
        : '';

    const locText = r.sourcePath
      ? (r.lineStart > 0 ? r.sourcePath + ':' + r.lineStart : r.sourcePath)
      : '';

    const citeBtn = r.isProofKind
      ? '<button data-action="insertCitation" data-id="' + esc(r.id) + '" title="Insert as \\\\auto{...}">\\\\auto{}</button>'
      : '';
    const importBtn = r.canImport
      ? '<button data-action="addImport" data-id="' + esc(r.id) + '" title="Add \\\\import{' + esc(r.sourcePath) + '}">+ Import</button>'
      : '';
    const defBtn = r.hasLocation
      ? '<button data-action="goToDef" data-id="' + esc(r.id) + '">Go to Def</button>'
      : '';

    return (
      '<div class="card" data-card-id="' + esc(r.id) + '">' +
        '<div class="card-head">' +
          '<span class="pill pill-kind">' + esc(r.kind) + '</span>' +
          preview +
          '<span class="cmd-code">' + esc(r.command) + '</span>' +
          visBadge +
        '</div>' +
        (r.purpose ? '<div class="purpose">' + esc(r.purpose) + '</div>' : '') +
        '<div class="meta-row">' +
          (locText
            ? '<a class="loc" data-action="goToDef" data-id="' + esc(r.id) + '">' + esc(locText) + '</a>'
            : '<span></span>') +
          '<span>' + (r.usageCount > 0 ? r.usageCount + ' usages' : '') + '</span>' +
        '</div>' +
        '<div class="actions">' +
          '<button class="primary" data-action="insert" data-id="' + esc(r.id) + '">Insert</button>' +
          citeBtn +
          importBtn +
          '<button data-action="copy" data-id="' + esc(r.id) + '">Copy</button>' +
          defBtn +
          '<button data-action="toggleDetails" data-id="' + esc(r.id) + '">Details ▾</button>' +
        '</div>' +
        '<div class="details-box" data-details-for="' + esc(r.id) + '" style="display:none;">Loading…</div>' +
      '</div>'
    );
  }

  resultsEl.addEventListener('click', (ev) => {
    const ex = ev.target.closest('[data-example]');
    if (ex) {
      qInput.value = ex.getAttribute('data-example') || '';
      sendSearch();
      return;
    }
    const loc = ev.target.closest('[data-open-path]');
    if (loc) {
      vscode.postMessage({
        type: 'openLocation',
        path: loc.getAttribute('data-open-path'),
        line: Number(loc.getAttribute('data-open-line') || '1'),
      });
      return;
    }
    const btn = ev.target.closest('[data-action]');
    if (!btn) return;
    const action = btn.getAttribute('data-action');
    const id = btn.getAttribute('data-id');
    if (!id) return;

    if (action === 'toggleDetails') {
      const box = resultsEl.querySelector('[data-details-for="' + CSS.escape(id) + '"]');
      if (!box) return;
      if (openDetails.has(id)) {
        openDetails.delete(id);
        box.style.display = 'none';
        btn.textContent = 'Details ▾';
      } else {
        openDetails.add(id);
        box.style.display = 'block';
        btn.textContent = 'Details ▴';
        vscode.postMessage({ type: 'loadDetails', id });
      }
      return;
    }
    if (action === 'insert') vscode.postMessage({ type: 'insert', id, asCitation: false });
    else if (action === 'insertCitation') vscode.postMessage({ type: 'insert', id, asCitation: true });
    else if (action === 'addImport') vscode.postMessage({ type: 'addImport', id });
    else if (action === 'copy') vscode.postMessage({ type: 'copy', id });
    else if (action === 'goToDef') vscode.postMessage({ type: 'goToDef', id });
  });

  function updateStats(stats) {
    if (!stats) return;
    if (stats.phase === 'ready') {
      statusText.textContent =
        stats.totalDocuments.toLocaleString() + ' commands · ' +
        stats.indexedTexFiles.toLocaleString() + ' modules';
    } else if (stats.phase === 'partial') {
      statusText.textContent =
        'Indexing .tex modules… (' + stats.totalDocuments.toLocaleString() + ' notations ready)';
    } else {
      statusText.textContent = 'Index empty';
    }
  }

  window.addEventListener('message', (ev) => {
    const msg = ev.data;
    if (!msg) return;

    if (msg.type === 'stats') {
      updateStats(msg.stats);
      return;
    }

    if (msg.type === 'setQuery') {
      qInput.value = msg.query || '';
      if (msg.focus) qInput.focus();
      return;
    }

    if (msg.type === 'noLibrary') {
      statusText.textContent = 'No Felix library detected';
      timingText.textContent = '';
      resultsEl.innerHTML =
        '<div class="empty">Open a workspace or <code>.tex</code> file inside a Felix library (containing <code>lexicon.tsv</code> or <code>prelude.tex</code>).</div>';
      return;
    }

    if (msg.type === 'indexing') {
      statusText.textContent = 'Building search index…';
      return;
    }

    if (msg.type === 'results') {
      updateStats(msg.stats);
      openDetails.clear();
      if (!msg.effectiveQuery) {
        timingText.textContent = '';
        renderEmptyPrompt();
        return;
      }
      timingText.textContent = msg.timingMs + 'ms';
      let html = '';
      if (msg.confidence === 'high' && msg.results.length > 0) {
        html = msg.results.map(renderCard).join('');
      } else if (msg.confidence === 'low' && msg.partialResults.length > 0) {
        html =
          '<div class="banner-warn">未找到同时覆盖全部核心词（<code>' +
          esc((msg.missingCoreTerms || []).join(', ')) +
          '</code>）的命令，以下为最相关的部分匹配候选：</div>' +
          msg.partialResults.map(renderCard).join('');
      } else {
        html =
          '<div class="empty">没有找到与 <code>' +
          esc(msg.query) +
          '</code> 匹配的命令。尝试减少限定词或换用中/英文数学术语。</div>';
      }
      resultsEl.innerHTML = html;
      return;
    }

    if (msg.type === 'details') {
      const box = resultsEl.querySelector('[data-details-for="' + CSS.escape(msg.id) + '"]');
      if (!box) return;
      let html = '';
      if (msg.arity !== undefined && msg.arity !== null) {
        html += '<div><strong>Arity:</strong> ' + esc(msg.arity) + (msg.section ? ' · <strong>Section:</strong> ' + esc(msg.section) : '') + '</div>';
      } else if (msg.section) {
        html += '<div><strong>Section:</strong> ' + esc(msg.section) + '</div>';
      }
      if (msg.statementHtml) {
        html += '<div style="margin-top:5px;"><strong>Declaration / Syntax</strong></div>';
        html += '<div class="stmt-box">' + msg.statementHtml + '</div>';
      }
      if (msg.imports && msg.imports.length > 0) {
        html += '<div><strong>Module imports:</strong> <code>' + esc(msg.imports.join(', ')) + '</code></div>';
      }
      if (msg.usages && msg.usages.length > 0) {
        html += '<div style="margin-top:6px;"><strong>Real Usages (' + msg.usages.length + ')</strong></div>';
        for (const u of msg.usages) {
          html +=
            '<div class="usage-item">' +
              '<a class="loc" data-open-path="' + esc(u.sourcePath) + '" data-open-line="' + esc(u.line) + '">' +
                esc(u.sourcePath + ':' + u.line) +
              '</a>' +
              '<div class="usage-excerpt">' + esc(u.excerpt) + '</div>' +
            '</div>';
        }
      } else {
        html += '<div style="margin-top:6px;opacity:0.7;">No indexed usages yet.</div>';
      }
      box.innerHTML = html;
    }
  });

  renderEmptyPrompt();
  vscode.postMessage({ type: 'ready' });
</script>
</body>
</html>`;
  }
}
