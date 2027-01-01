import crypto from 'node:crypto';
import path from 'node:path';
import * as vscode from 'vscode';
import type { FelixDiagnosticRecord, FelixSuggestion } from '../verifier/protocol';
import type { VerificationResult } from '../verifier/verificationRunner';
import { fileKey } from '../verifier/snapshots';
import { cacheFailureText, declarationCacheText, proofStateText, verificationVerdict } from '../verifier/verdict';

function escapeHtml(s: string): string {
  return s
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

/**
 * Extract the leading informative Felix macro or identifier tokens from a failing goal
 * so clicking "Search Lemmas" pre-populates Felix Command Search with a focused query.
 */
function buildGoalSearchQuery(goal: string): string {
  const skip = new Set(['Set', 'Prop', 'Apply', 'forall', 'exists', 'in', 'to']);
  const macros = Array.from(goal.matchAll(/\\([A-Za-z][A-Za-z0-9_]{3,})/g))
    .map((m) => m[1])
    .filter((w) => !skip.has(w));
  const unique = Array.from(new Set(macros)).slice(0, 2);
  if (unique.length > 0) {
    return `thm: ${unique.map((w) => `\\${w}`).join(' ')}`;
  }
  const words = Array.from(goal.matchAll(/\b([A-Za-z][A-Za-z0-9_]{3,})\b/g))
    .map((m) => m[1])
    .filter((w) => !skip.has(w));
  const uniqueWords = Array.from(new Set(words)).slice(0, 3);
  return uniqueWords.length > 0 ? `thm: ${uniqueWords.join(' ')}` : '';
}

export class FelixProofViewProvider implements vscode.WebviewViewProvider {
  public static readonly viewType = 'felix.proofView';

  private view?: vscode.WebviewView;
  private rendering?: string;
  private state: {
    status: 'idle' | 'running' | 'done' | 'error';
    progressText?: string;
    errorText?: string;
    result?: VerificationResult;
    focusedIndex: number;
  } = {
    status: 'idle',
    focusedIndex: 0,
  };

  constructor(
    private readonly onApplySuggestion: (s: FelixSuggestion) => Promise<void>,
    private readonly onTrialSuggestion: (entryPath: string, s: FelixSuggestion) => Promise<void>,
    private readonly onRevealSpan: (filePath: string, line: number, col: number) => Promise<void>,
  ) {}

  resolveWebviewView(webviewView: vscode.WebviewView): void {
    this.view = webviewView;
    webviewView.webview.options = {
      enableScripts: true,
    };

    webviewView.webview.onDidReceiveMessage(async (msg) => {
      if (!msg || typeof msg !== 'object' || msg.rendering !== this.rendering) return;
      if (msg.type === 'verify') {
        await vscode.commands.executeCommand('felix.verifyCurrentFile');
      } else if (msg.type === 'openPreview') {
        await vscode.commands.executeCommand('felix.openPreview');
      } else if (msg.type === 'openSettings') {
        await vscode.commands.executeCommand('felix.openSettingsPanel');
      } else if (msg.type === 'searchGoal' && typeof msg.query === 'string') {
        await vscode.commands.executeCommand('felix.focusSearchView', msg.query);
      } else if (msg.type === 'selectDiagnostic' && typeof msg.index === 'number') {
        this.state.focusedIndex = msg.index;
        this.render();
      } else if (msg.type === 'revealSpan') {
        await this.onRevealSpan(msg.path, msg.line, msg.col);
      } else if (msg.type === 'applySuggestion') {
        const s = this.findSuggestion(msg.diagIndex, msg.sugIndex);
        if (s) {
          await this.onApplySuggestion(s);
        }
      } else if (msg.type === 'trialSuggestion') {
        const s = this.findSuggestion(msg.diagIndex, msg.sugIndex);
        if (s && this.state.result) {
          await this.onTrialSuggestion(this.state.result.entryPath, s);
        }
      }
    });

    this.render();
  }

  private findSuggestion(diagIndex: number, sugIndex: number): FelixSuggestion | undefined {
    return this.state.result?.diagnostics[diagIndex]?.suggestions[sugIndex];
  }

  public setIdle(): void {
    this.state = { status: 'idle', focusedIndex: 0 };
    this.render();
  }

  public setRunning(entryPath: string, progressText?: string): void {
    this.state = {
      focusedIndex: 0,
      status: 'running',
      progressText: progressText ?? `Verifying ${path.basename(entryPath)}...`,
      errorText: undefined,
    };
    this.render();
  }

  public setResult(result: VerificationResult): void {
    this.state = {
      status: 'done',
      result,
      focusedIndex: 0,
    };
    this.render();
  }

  public setError(message: string): void {
    this.state = {
      focusedIndex: 0,
      status: 'error',
      errorText: message,
    };
    this.render();
  }

  /**
   * Automatically focus the diagnostic nearest to the user's cursor in the active file.
   */
  public syncCursor(filePath: string, zeroBasedLine: number): void {
    const res = this.state.result;
    if (!res || res.diagnostics.length <= 1) {
      return;
    }
    const target = fileKey(filePath);
    let bestIdx = -1;
    let bestDist = Number.POSITIVE_INFINITY;
    for (let i = 0; i < res.diagnostics.length; i++) {
      const span = res.diagnostics[i].primary_span;
      if (!span) continue;
      if (fileKey(span.path) !== target) continue;
      const dist = Math.abs(span.line - 1 - zeroBasedLine);
      if (dist < bestDist) {
        bestDist = dist;
        bestIdx = i;
      }
    }
    if (bestIdx >= 0 && bestIdx !== this.state.focusedIndex) {
      this.state.focusedIndex = bestIdx;
      this.render();
    }
  }

  private render(): void {
    if (!this.view) {
      return;
    }
    const nonce = crypto.randomBytes(16).toString('hex');
    this.rendering = crypto.randomBytes(16).toString('hex');
    const bodyHtml = this.buildBodyHtml();
    this.view.webview.html = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'nonce-${nonce}';" />
<style>
  :root {
    --pad: 10px;
  }
  body {
    font-family: var(--vscode-font-family);
    font-size: var(--vscode-font-size);
    color: var(--vscode-foreground);
    padding: var(--pad);
    margin: 0;
    line-height: 1.45;
  }
  .header {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    padding-bottom: 8px;
    border-bottom: 1px solid var(--vscode-panel-border);
    margin-bottom: 10px;
  }
  .badge {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    padding: 2px 8px;
    border-radius: 999px;
    font-weight: 600;
    font-size: 11px;
    letter-spacing: 0.02em;
  }
  .badge-ok { background: rgba(34, 197, 94, 0.18); color: #4ade80; }
  .badge-warn { background: rgba(251, 191, 36, 0.18); color: #fbbf24; }
  .badge-err { background: rgba(248, 113, 113, 0.18); color: #f87171; }
  .badge-idle { background: var(--vscode-badge-background); color: var(--vscode-badge-foreground); }
  .actions { display: flex; gap: 6px; }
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
  .stats {
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 6px;
    margin-bottom: 10px;
    font-size: 11px;
  }
  .stat {
    background: var(--vscode-editorWidget-background);
    border: 1px solid var(--vscode-panel-border);
    border-radius: 4px;
    padding: 5px 8px;
  }
  .stat-k { opacity: 0.72; display: block; font-size: 10px; }
  .stat-v { font-weight: 600; font-family: var(--vscode-editor-font-family); }
  .section {
    margin-bottom: 10px;
    background: var(--vscode-editorWidget-background);
    border: 1px solid var(--vscode-panel-border);
    border-radius: 5px;
    padding: 8px 10px;
  }
  .section-title {
    font-size: 11px;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    opacity: 0.8;
    margin-bottom: 5px;
  }
  .goal-box {
    font-family: var(--vscode-editor-font-family);
    background: var(--vscode-textCodeBlock-background);
    border-left: 3px solid var(--vscode-textLink-foreground);
    padding: 6px 8px;
    border-radius: 3px;
    white-space: pre-wrap;
    word-break: break-word;
  }
  .code-line {
    font-family: var(--vscode-editor-font-family);
    font-size: 12px;
    padding: 2px 0;
    white-space: pre-wrap;
    word-break: break-word;
  }
  .hyp-list { margin: 0; padding-left: 16px; }
  .hyp-list li { margin: 2px 0; }
  .diag-tabs { display: flex; flex-wrap: wrap; gap: 4px; margin-bottom: 8px; }
  .diag-tab.active {
    background: var(--vscode-button-background);
    color: var(--vscode-button-foreground);
  }
  .help-item {
    border-left: 2px solid #fbbf24;
    padding-left: 8px;
    margin: 4px 0;
    font-size: 12px;
  }
  .sug-card {
    border: 1px solid var(--vscode-panel-border);
    border-radius: 4px;
    padding: 6px 8px;
    margin-top: 6px;
  }
  .muted { opacity: 0.72; font-size: 11px; }
  a.loc {
    color: var(--vscode-textLink-foreground);
    cursor: pointer;
    text-decoration: underline;
    font-family: var(--vscode-editor-font-family);
    font-size: 11px;
  }
  details summary { cursor: pointer; font-weight: 600; font-size: 12px; }
</style>
</head>
<body>
${bodyHtml}
<script nonce="${nonce}">
  const api = acquireVsCodeApi();
  const vscode = { postMessage: msg => api.postMessage({...msg, rendering: '${this.rendering}'}) };
  document.addEventListener('click', (ev) => {
    const el = ev.target.closest('[data-action]');
    if (!el) return;
    const action = el.getAttribute('data-action');
    if (action === 'verify') vscode.postMessage({ type: 'verify' });
    else if (action === 'openPreview') vscode.postMessage({ type: 'openPreview' });
    else if (action === 'openSettings') vscode.postMessage({ type: 'openSettings' });
    else if (action === 'searchGoal') {
      vscode.postMessage({ type: 'searchGoal', query: el.getAttribute('data-query') || '' });
    } else if (action === 'selectDiagnostic') {
      vscode.postMessage({ type: 'selectDiagnostic', index: Number(el.getAttribute('data-index')) });
    } else if (action === 'revealSpan') {
      vscode.postMessage({
        type: 'revealSpan',
        path: el.getAttribute('data-path'),
        line: Number(el.getAttribute('data-line')),
        col: Number(el.getAttribute('data-col')),
      });
    } else if (action === 'applySuggestion') {
      vscode.postMessage({
        type: 'applySuggestion',
        diagIndex: Number(el.getAttribute('data-diag')),
        sugIndex: Number(el.getAttribute('data-sug')),
      });
    } else if (action === 'trialSuggestion') {
      vscode.postMessage({
        type: 'trialSuggestion',
        diagIndex: Number(el.getAttribute('data-diag')),
        sugIndex: Number(el.getAttribute('data-sug')),
      });
    }
  });
</script>
</body>
</html>`;
  }

  private buildBodyHtml(): string {
    if (this.state.status === 'idle') {
      return `
        <div class="header">
          <span class="badge badge-idle">IDLE</span>
          <div class="actions">
            <button class="primary" data-action="verify">▶ Verify</button>
            <button data-action="openPreview">Preview</button>
            <button data-action="openSettings" title="Felix Settings">⚙</button>
          </div>
        </div>
        <p class="muted">Open a Felix <code>.tex</code> file and press <code>Ctrl+Alt+R</code> to verify it. Felix reuses verified modules and resumes edited files at the first changed declaration when possible.</p>`;
    }

    if (this.state.status === 'running') {
      return `
        <div class="header">
          <span class="badge badge-warn">CHECKING…</span>
          <div class="actions"><button data-action="openPreview">Preview</button></div>
        </div>
        <p>${escapeHtml(this.state.progressText ?? 'Verifying...')}</p>`;
    }

    if (this.state.status === 'error') {
      return `
        <div class="header">
          <span class="badge badge-err">ERROR</span>
          <div class="actions"><button class="primary" data-action="verify">▶ Retry</button></div>
        </div>
        <div class="section"><div class="code-line">${escapeHtml(this.state.errorText ?? 'Unknown error')}</div></div>`;
    }

    const res = this.state.result!;
    const c = res.complete;
    const verdict = verificationVerdict(res);
    const badgeClass =
      verdict === 'verified'
        ? 'badge-ok'
        : verdict === 'completed_with_authority'
          ? 'badge-warn'
          : 'badge-err';
    const badgeLabel =
      verdict === 'verified'
        ? '✓ VERIFIED'
        : verdict === 'completed_with_authority'
          ? '⚠ CHECKED (ESCAPES)'
          : `✗ ${verdict.toUpperCase()}`;

    const declarations = verdict === 'invalid' ? undefined : declarationCacheText(c);
    const solverText = res.internalSolver
      ? `${res.internalSolver.proved}/${res.internalSolver.calls} (${res.internalSolver.percent})`
      : c.solver_searches !== undefined
        ? `${c.solver_searches} searches`
        : 'cached';
    const replayText =
      c.replay_calls !== undefined
        ? `${c.replay_calls} (${c.replay_nodes ?? 0} nodes)`
        : '0';

    let html = `
      <div class="header">
        <span class="badge ${badgeClass}">${escapeHtml(badgeLabel)}</span>
        <div class="actions">
          <button class="primary" data-action="verify">▶ Verify</button>
          <button data-action="openPreview">Preview</button>
        </div>
      </div>
      <div class="muted" style="margin-bottom:8px;">${escapeHtml(path.basename(res.entryPath))} · <code>${escapeHtml(res.felixSource)}</code></div>
      ${declarations ? `<div class="section">
        <div class="section-title">Current file</div>
        <div>${escapeHtml(declarations.detail)}</div>
      </div>` : ''}
      <div class="stats">
        <div class="stat"><span class="stat-k">Wall Time</span><span class="stat-v">${(c.timing.wall_ms / 1000).toFixed(2)}s</span></div>
        <div class="stat"><span class="stat-k">Cache Mode</span><span class="stat-v">${escapeHtml(c.cache_mode ?? 'unknown')}</span></div>
        <div class="stat"><span class="stat-k">Modules Reused</span><span class="stat-v">${c.module_hits ?? 0} / ${c.modules}</span></div>
        <div class="stat"><span class="stat-k">Modules Saved</span><span class="stat-v">${c.published_modules ?? 0}</span></div>
        <div class="stat"><span class="stat-k">Proof Hits</span><span class="stat-v">${c.proof_hits ?? 0}</span></div>
        <div class="stat"><span class="stat-k">Proof Repairs</span><span class="stat-v">${c.proof_repairs ?? 0}</span></div>
        <div class="stat"><span class="stat-k">Solver Searches</span><span class="stat-v">${c.solver_searches ?? 0}</span></div>
        <div class="stat"><span class="stat-k">Cache Write Errors</span><span class="stat-v">${c.cache_write_errors ?? 0}</span></div>
        <div class="stat"><span class="stat-k">Internal Solver</span><span class="stat-v">${escapeHtml(solverText)}</span></div>
        <div class="stat"><span class="stat-k">Kernel Replays</span><span class="stat-v">${escapeHtml(replayText)}</span></div>
      </div>`;

    const cacheFailure = cacheFailureText(c);
    if (cacheFailure) {
      html += `<div class="section"><strong>${escapeHtml(cacheFailure)}</strong></div>`;
    }
    if (c.authority && (c.authority.source_axioms > 0 || c.authority.omitted > 0)) {
      html += `<div class="section"><div class="section-title">Authority Escapes</div>
        <div>Source axioms: <strong>${c.authority.source_axioms}</strong> · Omitted proofs: <strong>${c.authority.omitted}</strong></div></div>`;
    }

    if (res.diagnostics.length === 0) {
      html += `<div class="section"><div class="section-title">Proof State</div>
        <div>${escapeHtml(proofStateText(verdict))}</div></div>`;
      return html;
    }

    if (res.diagnostics.length > 1) {
      html += `<div class="diag-tabs">`;
      res.diagnostics.forEach((d, idx) => {
        const cls = idx === this.state.focusedIndex ? 'diag-tab active' : 'diag-tab';
        html += `<button class="${cls}" data-action="selectDiagnostic" data-index="${idx}">#${idx + 1} ${escapeHtml(d.code)}</button>`;
      });
      html += `</div>`;
    }

    const idx = Math.min(this.state.focusedIndex, res.diagnostics.length - 1);
    html += this.renderDiagnostic(res.diagnostics[idx], idx);
    return html;
  }

  private renderDiagnostic(d: FelixDiagnosticRecord, idx: number): string {
    let html = `<div class="section">
      <div class="section-title">${escapeHtml(d.code)} · ${escapeHtml(d.phase)}</div>`;
    if (d.declaration) {
      html += `<div style="margin-bottom:4px;"><strong>${escapeHtml(d.declaration)}</strong>`;
      if (d.step_path.length > 0) {
        html += ` <span class="muted">(${escapeHtml(d.step_path.join(' › '))})</span>`;
      }
      html += `</div>`;
    }
    if (d.primary_span) {
      const sp = d.primary_span;
      html += `<div style="margin-bottom:6px;"><a class="loc" data-action="revealSpan" data-path="${escapeHtml(sp.path)}" data-line="${sp.line}" data-col="${sp.column}">${escapeHtml(path.basename(sp.path))}:${sp.line}:${sp.column}</a></div>`;
    }
    html += `<div class="code-line">${escapeHtml(d.message)}</div></div>`;

    if (d.goal) {
      const goalQuery = buildGoalSearchQuery(d.goal);
      html += `<div class="section">
        <div class="header" style="border-bottom:none;padding-bottom:0;margin-bottom:5px;">
          <div class="section-title" style="margin-bottom:0;">Goal</div>
          ${goalQuery ? `<button data-action="searchGoal" data-query="${escapeHtml(goalQuery)}" title="Search related lemmas in Felix Command Search">🔍 Search Lemmas</button>` : ''}
        </div>
        <div class="goal-box">${escapeHtml(d.goal)}</div>
      </div>`;
    }

    if (d.unproved_premises.length > 0) {
      html += `<div class="section"><div class="section-title">Unproved Premises</div>`;
      for (const up of d.unproved_premises) {
        html += `<div class="code-line"><strong>${escapeHtml(up.rule)}</strong> [#${up.position}]: ${escapeHtml(up.term)}</div>`;
      }
      html += `</div>`;
    }

    if (d.help.length > 0) {
      html += `<div class="section"><div class="section-title">Guidance</div>`;
      for (const h of d.help) {
        html += `<div class="help-item">${escapeHtml(h)}</div>`;
      }
      html += `</div>`;
    }

    if (d.suggestions.length > 0) {
      html += `<div class="section"><div class="section-title">Suggested Edits</div>`;
      d.suggestions.forEach((s, si) => {
        html += `<div class="sug-card">
          <div class="code-line"><code>${escapeHtml(s.original)}</code> → <strong><code>${escapeHtml(s.replacement)}</code></strong></div>
          <div class="muted" style="margin:3px 0 6px;">${escapeHtml(s.basis)}</div>
          <div class="actions">
            <button class="primary" data-action="applySuggestion" data-diag="${idx}" data-sug="${si}">Apply</button>
            <button data-action="trialSuggestion" data-diag="${idx}" data-sug="${si}">Trial Verify</button>
          </div>
        </div>`;
      });
      html += `</div>`;
    }

    if (d.bindings.length > 0 || d.hypotheses.length > 0) {
      html += `<div class="section"><details open><summary>Context (${d.bindings.length} locals, ${d.hypotheses.length} hypotheses)</summary>`;
      if (d.bindings.length > 0) {
        html += `<div class="muted" style="margin-top:6px;">Locals</div><ul class="hyp-list">`;
        for (const b of d.bindings) {
          html += `<li class="code-line">${escapeHtml(b)}</li>`;
        }
        html += `</ul>`;
      }
      if (d.hypotheses.length > 0) {
        html += `<div class="muted" style="margin-top:6px;">Hypotheses</div><ul class="hyp-list">`;
        for (const h of d.hypotheses) {
          html += `<li class="code-line">${escapeHtml(h)}</li>`;
        }
        html += `</ul>`;
      }
      html += `</details></div>`;
    }

    if (d.atp_attempts.length > 0) {
      html += `<div class="section"><details><summary>ATP Attempts (${d.atp_attempts.length})</summary>`;
      for (const a of d.atp_attempts) {
        html += `<div class="code-line" style="margin-top:4px;">Tier ${a.tier} (${escapeHtml(a.dialect)} ${escapeHtml(a.mode)}): <strong>${escapeHtml(a.status)}</strong> · ${a.elapsed_ms}ms / ${a.wall_budget_ms}ms · ${a.premise_count} premises</div>`;
      }
      html += `</details></div>`;
    }

    return html;
  }
}
