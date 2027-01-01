import crypto from 'node:crypto';
import path from 'node:path';
import * as vscode from 'vscode';
import type { FelixLexiconRegistry } from '../lexicon/inlineConcealProvider';
import type { FelixDiagnosticStore } from '../verifier/diagnosticMapper';
import { fileKey } from '../verifier/snapshots';
import { verificationVerdict } from '../verifier/verdict';
import { PreviewSources } from './previewSources';
import { PreviewExports } from './previewProcess';
import { generateDocIrSnapshot } from './docIrRunner';
import {
  escapeHtml,
  renderModuleHtml,
  type VerificationOverlay,
} from './mathmlRenderer';

export class FelixPreviewPanel implements vscode.Disposable {
  private panel?: vscode.WebviewPanel;
  private activeFilePath?: string;
  private generation = 0;
  private lastRequest = 0;
  private readonly exports = new PreviewExports();
  private rendering?: string;
  private updateTimer?: NodeJS.Timeout;
  private saveTimer?: NodeJS.Timeout;
  private readonly sources = new PreviewSources(() => this.invalidate());

  constructor(
    private readonly context: vscode.ExtensionContext,
    private readonly output: vscode.OutputChannel,
    private readonly lexiconRegistry: FelixLexiconRegistry,
    private readonly diagnosticStore: FelixDiagnosticStore,
  ) {}

  public async openForFile(filePath: string): Promise<void> {
    if (!this.isOpenFor(filePath)) this.sources.clear();
    this.activeFilePath = path.resolve(filePath);
    if (!this.panel) {
      this.panel = vscode.window.createWebviewPanel(
        'felix.mathmlPreview',
        `Felix Preview: ${path.basename(filePath)}`,
        { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
        {
          enableScripts: true,
          retainContextWhenHidden: true,
        },
      );
      this.panel.onDidDispose(() => {
        this.exports.cancel();
        this.cancelRefresh();
        if (this.saveTimer) clearTimeout(this.saveTimer);
        this.saveTimer = undefined;
        this.sources.clear();
        this.panel = undefined;
        this.activeFilePath = undefined;
      });
      this.panel.webview.onDidReceiveMessage(async (msg) => {
        if (!msg || typeof msg !== 'object' || msg.rendering !== this.rendering) return;
        if (msg.type === 'jumpToLine' && typeof msg.line === 'number' && this.activeFilePath) {
          const uri = vscode.Uri.file(this.activeFilePath);
          const doc = await vscode.workspace.openTextDocument(uri);
          if (msg.rendering !== this.rendering) return;
          const editor = await vscode.window.showTextDocument(doc, {
            viewColumn: vscode.ViewColumn.One,
            preserveFocus: false,
          });
          if (msg.rendering !== this.rendering) return;
          const pos = new vscode.Position(Math.max(0, msg.line - 1), 0);
          editor.selection = new vscode.Selection(pos, pos);
          editor.revealRange(new vscode.Range(pos, pos), vscode.TextEditorRevealType.InCenter);
        } else if (msg.type === 'verify') {
          if (this.activeFilePath) {
            const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(this.activeFilePath));
            if (msg.rendering !== this.rendering) return;
            await vscode.window.showTextDocument(doc, {viewColumn: vscode.ViewColumn.One});
            if (msg.rendering === this.rendering) await vscode.commands.executeCommand('felix.verifyCurrentFile');
          }
        } else if (msg.type === 'settings') {
          await vscode.commands.executeCommand('felix.openSettingsPanel');
        } else if (msg.type === 'refresh' && this.activeFilePath) {
          await this.refreshNow(this.activeFilePath);
        }
      });
    } else {
      this.panel.title = `Felix Preview: ${path.basename(filePath)}`;
      this.panel.reveal(vscode.ViewColumn.Beside, true);
    }

    await this.refreshNow(this.activeFilePath);
  }

  public isOpenFor(filePath: string): boolean {
    return (
      this.panel !== undefined &&
      this.activeFilePath !== undefined &&
      fileKey(filePath) === fileKey(this.activeFilePath)
    );
  }

  private cancelRefresh(): void {
    this.generation++;
    if (this.updateTimer) clearTimeout(this.updateTimer);
    this.updateTimer = undefined;
  }

  public invalidate(entry?: string): void {
    if (!this.panel || (entry && !this.isOpenFor(entry))) return;
    this.cancelRefresh();
    this.sources.clear(false);
    this.renderWebview('<p>Preview out of date. Save and refresh to view current source.</p>');
  }

  public sourceChanged(file?: string): void {
    if (this.panel && this.sources.affects(file)) this.invalidate();
  }

  public sourceSaved(filePath: string): void {
    const entry = this.activeFilePath;
    if (!this.panel || !entry || !this.sources.includesSavedFile(entry, filePath)) return;
    // The workspace watcher may report the save just after the editor.
    // It should invalidate stale content without cancelling this new read.
    if (this.saveTimer) clearTimeout(this.saveTimer);
    this.saveTimer = setTimeout(() => {
      this.saveTimer = undefined;
      if (this.isOpenFor(entry)) void this.refreshNow(entry);
    }, 180);
  }

  public scheduleRefresh(filePath: string, delayMs = 200): void {
    if (!this.panel || !this.isOpenFor(filePath)) {
      return;
    }
    this.cancelRefresh();
    this.updateTimer = setTimeout(() => {
      this.updateTimer = undefined;
      void this.refreshNow(filePath);
    }, delayMs);
  }

  public syncEditorLine(filePath: string, oneBasedLine: number): void {
    if (!this.panel || !this.isOpenFor(filePath)) {
      return;
    }
    void this.panel.webview.postMessage({ type: 'scrollToLine', line: oneBasedLine });
  }

  private buildOverlay(filePath: string, graph?: string): VerificationOverlay {
    const res = this.diagnosticStore.getLastResult(filePath);
    if (!res || !graph || graph !== res.complete.source_graph_id) {
      return { outcome: 'unverified', errorLines: new Set(), errorDeclarations: new Set() };
    }
    const errorLines = new Set<number>();
    const errorDeclarations = new Set<string>();
    const norm = fileKey(filePath);
    for (const d of res.diagnostics) {
      const target = d.primary_span?.path ?? d.module;
      if (!target || fileKey(target) !== norm) continue;
      if (d.declaration) errorDeclarations.add(d.declaration);
      if (d.primary_span) {
        errorLines.add(d.primary_span.line);
      }
    }
    const verdict = verificationVerdict(res);
    const outcome = verdict === 'invalid' ? 'unverified' : verdict;
    return { outcome, errorLines, errorDeclarations };
  }

  public async refreshNow(filePath: string, retry = true): Promise<void> {
    if (!this.panel) {
      return;
    }
    if (!this.isOpenFor(filePath)) return;
    if (this.saveTimer) clearTimeout(this.saveTimer);
    this.saveTimer = undefined;
    this.cancelRefresh();
    const generation = this.generation;
    const request = ++this.lastRequest;
    this.sources.clear(false);
    this.panel.title = `Felix Preview: ${path.basename(filePath)}`;
    this.renderWebview(
        `<div class="flx-loading">⏳ Exporting MathML IR for <code>${escapeHtml(path.basename(filePath))}</code>…<div style="margin-top:4px;opacity:0.75;font-size:12px;">Deep modules with hundreds of imports may take a few seconds on first parse.</div></div>`,
    );

    try {
      const snap = await this.exports.run(signal => generateDocIrSnapshot(
        filePath, this.context, this.output, signal, () => this.lexiconRegistry.getLexiconForFile(filePath),
      ));
      if (request !== this.lastRequest || !this.isOpenFor(filePath)) return;
      if (generation !== this.generation) {
        // A file notification can precede even the first response. Never
        // display a revoked result. Only keep filenames for the next save
        // and allow one fresh read once the watcher has settled.
        this.sources.rememberNames(filePath, snap.module.source_files);
        if (retry && !this.updateTimer && !this.saveTimer) {
          this.updateTimer = setTimeout(() => {
            this.updateTimer = undefined;
            if (request === this.lastRequest) void this.refreshNow(filePath, false);
          }, 180);
        }
        return;
      }
      const live = () => generation === this.generation && this.isOpenFor(filePath);
      const files = snap.module.source_files;
      const current = await this.sources.bind(filePath, files, live);
      if (!live()) return;
      if (!current || vscode.workspace.textDocuments.some(d =>
        d.uri.scheme === 'file' && d.isDirty && this.sources.affects(d.fileName))) {
        this.invalidate();
        return;
      }
      const overlay = this.buildOverlay(filePath, files?.length ? snap.module.source_graph_id : undefined);
      this.renderWebview(renderModuleHtml(snap.module, snap.lexicon, overlay));
    } catch (err) {
      if (generation !== this.generation || !this.isOpenFor(filePath)) return;
      this.sources.clear(false);
      const banner = `<div class="flx-stale-banner">
        <strong>Preview parse incomplete:</strong> ${escapeHtml(String(err))}
        <div style="margin-top:4px;opacity:0.8;">Save valid syntax to refresh.</div>
      </div>`;
      this.renderWebview(banner);
    }
  }

  private renderWebview(bodyHtml: string): void {
    if (!this.panel) return;
    const nonce = crypto.randomBytes(16).toString('hex');
    this.rendering = crypto.randomBytes(16).toString('hex');
    this.panel.webview.html = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'nonce-${nonce}';" />
<style>
  :root {
    --font-sans: var(--vscode-font-family, -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif);
    --font-serif: "STIX Two Text", "Cambria", "Charter", Georgia, serif;
    --font-math: "STIX Two Math", "Cambria Math", "Latin Modern Math", math, serif;
    --font-mono: var(--vscode-editor-font-family, ui-monospace, Consolas, monospace);
    --surface: var(--vscode-editorWidget-background, rgba(127, 127, 127, 0.08));
    --border: var(--vscode-panel-border, rgba(127, 127, 127, 0.25));
    --accent: var(--vscode-textLink-foreground, #4e94ce);
  }
  body {
    margin: 0;
    padding: 16px 22px 48px;
    font-family: var(--font-serif);
    font-size: 15px;
    line-height: 1.65;
    color: var(--vscode-editor-foreground);
    background: var(--vscode-editor-background);
  }
  math {
    font-family: var(--font-math);
    font-size: 1.04em;
    math-style: compact;
  }
  math.flx-math { display: inline math; vertical-align: baseline; }
  math mtext { font-family: var(--font-serif); font-size: 0.94em; }
  math mi[mathvariant="normal"] { font-style: normal; }
  .flx-toolbar {
    position: sticky;
    top: 0;
    z-index: 10;
    display: flex;
    justify-content: flex-end;
    gap: 8px;
    padding: 6px 0 10px;
    background: var(--vscode-editor-background);
    border-bottom: 1px solid var(--border);
    margin-bottom: 14px;
    font-family: var(--font-sans);
  }
  .flx-toolbar button {
    background: var(--vscode-button-secondaryBackground);
    color: var(--vscode-button-secondaryForeground);
    border: none;
    border-radius: 4px;
    padding: 4px 10px;
    font-size: 12px;
    cursor: pointer;
  }
  .flx-toolbar button.primary {
    background: var(--vscode-button-background);
    color: var(--vscode-button-foreground);
  }
  .flx-doc-header {
    display: flex;
    align-items: flex-start;
    justify-content: space-between;
    gap: 12px;
    margin-bottom: 10px;
  }
  .flx-doc-id {
    font-family: var(--font-mono);
    font-size: 12px;
    opacity: 0.7;
  }
  .flx-doc-title {
    margin: 2px 0 0;
    font-family: var(--font-sans);
    font-size: 22px;
    line-height: 1.25;
  }
  .flx-pill {
    font-family: var(--font-sans);
    font-size: 12px;
    font-weight: 600;
    padding: 3px 10px;
    border-radius: 999px;
    white-space: nowrap;
  }
  .pill-ok { background: rgba(34, 197, 94, 0.18); color: #4ade80; }
  .pill-warn { background: rgba(251, 191, 36, 0.18); color: #fbbf24; }
  .pill-err { background: rgba(248, 113, 113, 0.18); color: #f87171; }
  .pill-parsed { background: rgba(127, 127, 127, 0.18); color: inherit; }
  .flx-imports {
    font-family: var(--font-sans);
    font-size: 12px;
    opacity: 0.8;
    margin-bottom: 16px;
  }
  .flx-imports code {
    font-family: var(--font-mono);
    background: var(--surface);
    padding: 1px 5px;
    border-radius: 3px;
    margin-right: 4px;
  }
  .flx-heading {
    font-family: var(--font-sans);
    margin: 22px 0 8px;
    cursor: pointer;
    border-bottom: 1px solid var(--border);
    padding-bottom: 4px;
  }
  .flx-prose-math[display="block"] {
    display: block math;
    math-style: normal;
    margin-block: 0.55em;
    overflow-x: auto;
  }
  .flx-equation { display: grid; grid-template-columns: minmax(0, 1fr) auto; align-items: center; gap: .7em; }
  .flx-eqno { font-variant-numeric: tabular-nums; }
  .flx-tex-fallback { white-space: pre-wrap; overflow-wrap: anywhere; }
  .flx-narrative {
    margin: 8px 0 12px;
    cursor: pointer;
  }
  .flx-decl {
    background: var(--surface);
    border: 1px solid var(--border);
    border-left-width: 4px;
    border-radius: 6px;
    padding: 10px 14px;
    margin: 12px 0;
    cursor: pointer;
    transition: box-shadow 0.15s ease;
  }
  .flx-decl:hover { box-shadow: 0 0 0 1px var(--accent); }
  .flx-decl.active-sync { box-shadow: 0 0 0 2px var(--accent); }
  .flx-decl.kind-def { border-left-color: #14b8a6; }
  .flx-decl.kind-thm { border-left-color: #3b82f6; }
  .flx-decl.kind-struct { border-left-color: #a855f7; }
  .flx-decl.kind-ind { border-left-color: #ec4899; }
  .flx-decl.kind-ax { border-left-color: #f59e0b; }
  .flx-decl.kind-cls { border-left-color: #22c55e; }
  .flx-decl.has-error { border-left-color: #ef4444; background: rgba(239, 68, 68, 0.08); }
  .flx-decl-head {
    display: flex;
    align-items: center;
    gap: 8px;
    font-family: var(--font-sans);
    font-size: 12px;
    margin-bottom: 6px;
  }
  .flx-kind-tag { font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em; opacity: 0.85; }
  .flx-decl-title { font-weight: 600; }
  .flx-decl-marker {
    font-family: var(--font-mono);
    font-size: 11px;
    opacity: 0.75;
    background: rgba(127, 127, 127, 0.15);
    padding: 1px 5px;
    border-radius: 3px;
  }
  .flx-decl-spacer { flex: 1; }
  .flx-decl-line { font-family: var(--font-mono); font-size: 11px; opacity: 0.6; }
  .decl-badge { font-size: 11px; font-weight: 700; padding: 1px 6px; border-radius: 999px; }
  .decl-ok { color: #4ade80; }
  .decl-err { color: #f87171; background: rgba(248, 113, 113, 0.18); }
  .flx-kw { font-weight: 600; }
  .flx-implicit-parameters {
    margin-top: .35em;
    color: var(--vscode-descriptionForeground, currentColor);
    font: .89em var(--font-sans);
  }
  .flx-cite {
    overflow-wrap: anywhere;
    font-family: var(--font-mono);
    font-size: 12px;
    color: var(--accent);
    background: rgba(127, 127, 127, 0.12);
    padding: 0 4px;
    border-radius: 3px;
  }
  .flx-proof-block {
    margin-top: 8px;
    padding-top: 6px;
    border-top: 1px dashed var(--border);
  }
  .flx-proof-block summary {
    font-family: var(--font-sans);
    font-size: 12px;
    font-weight: 600;
    opacity: 0.78;
    cursor: pointer;
  }
  .flx-step { margin: 5px 0; }
  .flx-conjuncts {
    margin-block: .25em .5em;
    padding-inline-start: 1.85em;
    line-height: 1.6;
  }
  .flx-conjuncts > li { padding-inline-start: .2em; }
  .flx-conjuncts > li + li { margin-block-start: .25em; }
  .flx-conjuncts > li::marker {
    color: var(--vscode-descriptionForeground, currentColor);
    font-variant-numeric: tabular-nums;
  }
  .flx-conjuncts .flx-conjuncts { margin-block-end: 0; }
  .flx-conjuncts ol { list-style-type: lower-alpha; }
  .flx-conjuncts ul { list-style-type: circle; }
  .flx-omitted { color: #fbbf24; font-weight: 600; }
  .flx-subproof {
    border-left: 2px solid var(--border);
    padding-left: 12px;
    margin: 6px 0;
  }
  .flx-calc { container-type: inline-size; overflow-x: auto; }
  .flx-calc-table { border-collapse: collapse; margin: 6px 0; }
  .flx-calc-table td { padding: 2px 6px; vertical-align: baseline; }
  .calc-lhs { text-align: right; }
  .calc-rel { text-align: center; }
  .calc-just { font-size: 12px; opacity: 0.8; padding-left: 12px; }
  /* Keep the relation column aligned when a narrow proof puts reasons below each step. */
  @container (max-width: 720px) {
    .flx-calc-table { display: block; }
    .flx-calc-table tbody {
      display: grid;
      grid-template-columns: max-content max-content minmax(0, 1fr);
      align-items: baseline;
    }
    .flx-calc-table tr { display: contents; }
    .flx-calc-table .calc-just {
      grid-column: 1 / -1;
      padding: 0 6px 7px 18px;
      overflow-wrap: anywhere;
    }
    .flx-calc-table .calc-just:empty { display: none; }
  }
  .flx-var.peer-hl {
    background: rgba(59, 130, 246, 0.25);
    border-radius: 2px;
  }
  .flx-loading {
    font-family: var(--font-sans);
    font-size: 13px;
    padding: 16px;
    border: 1px dashed var(--border);
    border-radius: 6px;
    opacity: 0.9;
  }
  .flx-stale-banner {
    font-family: var(--font-sans);
    font-size: 12px;
    background: rgba(251, 191, 36, 0.14);
    border: 1px solid rgba(251, 191, 36, 0.4);
    border-radius: 6px;
    padding: 8px 12px;
    margin-bottom: 12px;
    white-space: pre-wrap;
  }
</style>
</head>
<body>
  <div class="flx-toolbar">
    <button class="primary" data-cmd="verify">▶ Verify</button>
    <button data-cmd="refresh">↻ Refresh Preview</button>
    <button data-cmd="settings">⚙ Settings</button>
  </div>
  <main id="doc">${bodyHtml}</main>
  <script nonce="${nonce}">
    const api = acquireVsCodeApi();
    const vscode = { postMessage: msg => api.postMessage({...msg, rendering: '${this.rendering}'}) };
    document.addEventListener('click', (ev) => {
      const btn = ev.target.closest('[data-cmd]');
      if (btn) {
        vscode.postMessage({ type: btn.getAttribute('data-cmd') });
        return;
      }
      if (ev.target.closest('summary')) return;
      const block = ev.target.closest('[data-source-line]');
      if (block) {
        const line = Number(block.getAttribute('data-source-line'));
        if (Number.isFinite(line) && line > 0) {
          vscode.postMessage({ type: 'jumpToLine', line });
        }
      }
    });

    // Synchronized variable highlighting by scoped vid within the same declaration.
    document.addEventListener('mouseover', (ev) => {
      const v = ev.target.closest('[data-vid]');
      if (!v) return;
      const vid = v.getAttribute('data-vid');
      const scope = v.closest('.flx-decl') || document;
      scope.querySelectorAll('[data-vid="' + CSS.escape(vid) + '"]').forEach((el) => el.classList.add('peer-hl'));
    });
    document.addEventListener('mouseout', (ev) => {
      const v = ev.target.closest('[data-vid]');
      if (!v) return;
      document.querySelectorAll('.peer-hl').forEach((el) => el.classList.remove('peer-hl'));
    });

    // Follow active editor line.
    window.addEventListener('message', (ev) => {
      const msg = ev.data;
      if (!msg || msg.type !== 'scrollToLine') return;
      const nodes = Array.from(document.querySelectorAll('[data-source-line]'));
      let best = null;
      for (const n of nodes) {
        const l = Number(n.getAttribute('data-source-line'));
        if (l <= msg.line) best = n;
        else break;
      }
      document.querySelectorAll('.active-sync').forEach((el) => el.classList.remove('active-sync'));
      if (best) {
        best.classList.add('active-sync');
        best.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
      }
    });
  </script>
</body>
</html>`;
  }

  public dispose(): void {
    this.exports.cancel();
    this.cancelRefresh();
    this.sources.clear();
    this.panel?.dispose();
  }
}
