import crypto from 'node:crypto';
import { customModes, services } from '../ai/providers';
import { editEndpointKey, readAI, saveAI, secretId, errorText } from '../ai/settings';
import * as vscode from 'vscode';
import {
  readFelixConfig,
  resolveFelixBinary,
} from '../runtime/binaryResolver';
import { inspectStoreStats, isValidFelixStoreDir } from '../runtime/storeCacheManager';
import { resolveFelixWorkspace } from '../runtime/workspaceResolver';

function escapeHtml(s: string): string {
  return s
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function formatBytes(bytes: number): string {
  if (bytes >= 1024 ** 3) return `${(bytes / 1024 ** 3).toFixed(2)} GiB`;
  if (bytes >= 1024 ** 2) return `${(bytes / 1024 ** 2).toFixed(1)} MiB`;
  if (bytes >= 1024) return `${(bytes / 1024).toFixed(1)} KiB`;
  return `${bytes} B`;
}

export class FelixSettingsPanel implements vscode.Disposable {
  private panel?: vscode.WebviewPanel;
  private activeFile?: string;
  private storeDir?: string;

  constructor(
    private readonly context: vscode.ExtensionContext,
    private readonly onConfigSaved: () => void,
  ) {}

  public async open(): Promise<void> {
    // Opening the webview can change activeTextEditor in a multi-root workspace.
    const editor = vscode.window.activeTextEditor;
    if (editor?.document.uri.scheme === 'file') this.activeFile = editor.document.fileName;
    if (!this.panel) {
      this.panel = vscode.window.createWebviewPanel(
        'felix.settingsPanel',
        'Felix Settings',
        vscode.ViewColumn.Active,
        { enableScripts: true, retainContextWhenHidden: true },
      );
      this.panel.onDidDispose(() => {
        this.panel = undefined;
        this.activeFile = undefined;
        this.storeDir = undefined;
      });
      this.panel.webview.onDidReceiveMessage(async (msg) => {
        if (!msg || typeof msg !== 'object') return;
        await this.handleMessage(msg);
      });
    } else {
      this.panel.reveal(vscode.ViewColumn.Active);
    }
    await this.render();
  }

  private resolveActiveStoreInfo() {
    const cfg = readFelixConfig();
    const wsFolder = vscode.workspace.workspaceFolders?.[0]?.uri.fsPath;
    const sampleFile = this.activeFile ?? (wsFolder
      ? `${wsFolder}/library/prelude.tex`
      : this.context.globalStorageUri.fsPath);
    return resolveFelixWorkspace(sampleFile, this.context, cfg);
  }

  private async handleMessage(msg: Record<string, unknown>): Promise<void> {
    if (msg.type === 'ai') {
      try {
        if (msg.action === 'keyStatus' || msg.action === 'setKey' || msg.action === 'clearKey') {
          const baseUrl = String(msg.baseUrl ?? '').trim();
          let id: string;
          try { id = secretId(baseUrl); } catch (error) {
            if (msg.action !== 'keyStatus') throw error;
            await this.panel?.webview.postMessage({ type: 'keyStatus', baseUrl, invalid: true });
            return;
          }
          if (msg.action !== 'keyStatus') await editEndpointKey(this.context, baseUrl, msg.action);
          const hasKey = !!await this.context.secrets.get(id);
          await this.panel?.webview.postMessage({ type: 'keyStatus', baseUrl, hasKey });
          return;
        }
        if (msg.action === 'saveAI') {
          await saveAI(msg);
          vscode.window.setStatusBarMessage('Felix AI settings saved.', 3000);
        } else if (msg.action === 'test') {
          const current = readAI();
          if (msg.baseUrl !== current.baseUrl || msg.model !== current.model ||
              msg.openRouterProvider !== current.openRouterProvider ||
                msg.thinking !== current.thinking || msg.customThinking !== current.customThinking ||
                Number(msg.timeoutMs) !== current.timeoutMs || Number(msg.maxTokens) !== current.maxTokens) {
            void vscode.window.showWarningMessage('Save AI settings before testing.');
            return;
          }
          await vscode.commands.executeCommand('felix.ai.' + msg.action);
        }
        await this.render();
      } catch (e) { void vscode.window.showErrorMessage(errorText(e)); }
      return;
    }
    if (msg.type === 'browseFile') {
      const targetKey = String(msg.key || 'executablePath');
      const picked = await vscode.window.showOpenDialog({
        canSelectFiles: true,
        canSelectFolders: false,
        canSelectMany: false,
        title: 'Select felix executable',
        filters:
          process.platform === 'win32'
            ? { Executables: ['exe', 'cmd', 'bat'], 'All Files': ['*'] }
            : undefined,
      });
      if (picked && picked[0]) {
        await vscode.workspace
          .getConfiguration('felix')
          .update(targetKey, picked[0].fsPath, vscode.ConfigurationTarget.Global);
        this.onConfigSaved();
        await this.render();
      }
      return;
    }

    if (msg.type === 'browseStoreFolder') {
      const picked = await vscode.window.showOpenDialog({
        canSelectFiles: false,
        canSelectFolders: true,
        canSelectMany: false,
        title: 'Select Felix cache store directory',
      });
      if (picked && picked[0]) {
        await vscode.workspace
          .getConfiguration('felix')
          .update('storeDirectory', picked[0].fsPath, vscode.ConfigurationTarget.Global);
        this.onConfigSaved();
        await this.render();
      }
      return;
    }

    if (msg.type === 'resetKey') {
      const key = String(msg.key || '');
      if (key) {
        await vscode.workspace
          .getConfiguration('felix')
          .update(key, '', vscode.ConfigurationTarget.Global);
        this.onConfigSaved();
        await this.render();
      }
      return;
    }

    if (msg.type === 'save' && msg.values && typeof msg.values === 'object') {
      const vals = msg.values as Record<string, unknown>;
      const target =
        msg.scope === 'workspace' && vscode.workspace.workspaceFolders?.length
          ? vscode.ConfigurationTarget.Workspace
          : vscode.ConfigurationTarget.Global;
      const cfg = vscode.workspace.getConfiguration('felix');

      const moduleJobs = Number(vals.moduleJobs);
      const atpTotalBytes = Number(vals.atpTotalMib) * 1024 * 1024;
      if (moduleJobs > 1024 || ![moduleJobs, atpTotalBytes].every(n => Number.isSafeInteger(n) && n >= 0)) {
        void vscode.window.showErrorMessage('Use 0–1024 workers and a non-negative whole number of bytes. Clear either field for automatic scheduling.');
        return;
      }
      const updates: Array<[string, unknown]> = [
        ['executablePath', String(vals.executablePath ?? '').trim()],
        ['storeStrategy', String(vals.storeStrategy ?? 'workspace')],
        ['storeDirectory', String(vals.storeDirectory ?? '').trim()],
        ['moduleJobs', moduleJobs],
        ['atpTotalBytes', atpTotalBytes],
        ['showModuleTimeline', Boolean(vals.showModuleTimeline)],
        ['autoSaveBeforeVerify', Boolean(vals.autoSaveBeforeVerify)],
        ['verifyOnSave', Boolean(vals.verifyOnSave)],
        ['forceEnableForAllTex', Boolean(vals.forceEnableForAllTex)],
        ['inlineSymbols.enabled', Boolean(vals.inlineSymbolsEnabled)],
        ['inlineSymbols.revealMode', String(vals.inlineSymbolsRevealMode ?? 'token')],
        ['inlineSymbols.compactSimpleSubscripts', Boolean(vals.compactSimpleSubscripts)],
        ['preview.autoUpdateOnSave', Boolean(vals.previewAutoUpdate)],
      ];

      for (const [k, v] of updates) {
        await cfg.update(k, v, target);
      }
      this.onConfigSaved();
      vscode.window.showInformationMessage(
        `Felix: Settings saved (${target === vscode.ConfigurationTarget.Workspace ? 'Workspace' : 'User'}).`,
      );
      await this.render();
      return;
    }

    const storeDir = this.storeDir;
    if (!storeDir) return;
    if (msg.type === 'revealStore') {
      if (isValidFelixStoreDir(storeDir)) {
        await vscode.commands.executeCommand('revealFileInOS', vscode.Uri.file(storeDir));
      } else {
        void vscode.window.showInformationMessage('No readable Felix store at the selected location.');
      }
    }
    if (msg.type === 'scanStore') {
      const panel = this.panel;
      const stats = await inspectStoreStats(storeDir);
      if (panel !== this.panel || storeDir !== this.storeDir) return;
      const row = (label: string, usage: { bytes: number; files: number }) =>
        [label, `${formatBytes(usage.bytes)} (${usage.files} ${usage.files === 1 ? 'file' : 'files'})`];
      await panel?.webview.postMessage({
        type: 'storeStats',
        rows: stats ? [
          row('Total file size', stats.total),
          row('Module heads', stats.groups.v2heads),
          row('Drafts', stats.groups.v2drafts),
          row('Declaration indices', stats.groups.v2indices),
          row('Shared blocks', stats.groups.v2blocks),
          row('Block references', stats.groups.v2refs),
          row('Metadata', stats.groups.v2meta),
          row('Other files', stats.groups.other),
        ] : [],
        note: !stats ? 'No readable Felix store at the selected location.'
          : stats.incomplete ? 'Partial scan. Some files changed or could not be read.'
          : 'Shared blocks are counted once. Symbolic links are skipped.',
      });
    }
  }

  private async render(): Promise<void> {
    if (!this.panel) return;
    const cfg = readFelixConfig();
    const vsCfg = vscode.workspace.getConfiguration('felix');
    const felix = resolveFelixBinary(this.context, cfg);
    const ws = this.resolveActiveStoreInfo();

    this.storeDir = ws.storeDir;
    const nonce = crypto.randomBytes(16).toString('hex');
    const atpTotalMib = cfg.atpTotalBytes / (1024 * 1024);
    const inlineEnabled = vsCfg.get<boolean>('inlineSymbols.enabled', true);
    const revealMode = vsCfg.get<string>('inlineSymbols.revealMode', 'token');
    const compactSub = vsCfg.get<boolean>('inlineSymbols.compactSimpleSubscripts', true);
    const previewAuto = vsCfg.get<boolean>('preview.autoUpdateOnSave', true);
    const hasWorkspace = Boolean(vscode.workspace.workspaceFolders?.length);
    const ai = readAI();
    let hasKey = false;
    try {
      hasKey = !!await this.context.secrets.get(secretId(ai.baseUrl));
    }
    catch { /* No valid endpoint yet. */ }
    if (!this.panel) return;
    const formScript = this.panel.webview.asWebviewUri(vscode.Uri.joinPath(this.context.extensionUri, 'dist', 'aiForm.js'));

    this.panel.webview.html = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'nonce-${nonce}';" />
<style>
  body {
    font-family: var(--vscode-font-family);
    color: var(--vscode-foreground);
    background: var(--vscode-editor-background);
    max-width: 880px;
    margin: 0 auto;
    padding: 20px 24px 48px;
    line-height: 1.5;
  }
  h1 { margin: 0 0 4px; font-size: 20px; }
  .subtitle { opacity: 0.75; font-size: 12px; margin-bottom: 18px; }
  .card {
    background: var(--vscode-editorWidget-background);
    border: 1px solid var(--vscode-panel-border);
    border-radius: 6px;
    padding: 14px 16px;
    margin-bottom: 14px;
  }
  .card h2 {
    margin: 0 0 10px;
    font-size: 13px;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    opacity: 0.85;
  }
  [hidden] { display: none !important; }
  #aiPanel input[type="text"], #aiPanel select { min-width: 0; }
  #aiKeys { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }
  @media (max-width: 560px) {
    #aiPanel .row { flex-wrap: wrap; }
    #aiPanel .row label { flex-basis: 100%; }
  }
  .row {
    display: flex;
    align-items: center;
    gap: 8px;
    margin-bottom: 10px;
  }
  .row label {
    min-width: 190px;
    font-size: 12px;
    font-weight: 600;
  }
  input[type="text"], input[type="number"], select {
    flex: 1;
    background: var(--vscode-input-background);
    color: var(--vscode-input-foreground);
    border: 1px solid var(--vscode-input-border, var(--vscode-panel-border));
    border-radius: 3px;
    padding: 5px 8px;
    font-family: var(--vscode-editor-font-family);
    font-size: 12px;
  }
  input[type="number"] { box-sizing: border-box; width: 140px; max-width: 100%; height: 28px; flex: none; }
  .grid-2 {
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 10px 18px;
  }
  .field { display: flex; flex-direction: column; gap: 4px; }
  @media (max-width: 600px) {
    .grid-2 { grid-template-columns: minmax(0, 1fr); }
    .field { overflow-wrap: anywhere; }
  }
  .field label { font-size: 12px; font-weight: 600; }
  .hint { font-size: 11px; opacity: 0.72; }
  .resolved {
    font-size: 11px;
    font-family: var(--vscode-editor-font-family);
    opacity: 0.8;
    margin: -4px 0 10px 198px;
    word-break: break-all;
  }
  .checks { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 8px; }
  .check-item { display: flex; align-items: center; gap: 6px; font-size: 12px; cursor: pointer; }
  button {
    background: var(--vscode-button-secondaryBackground);
    color: var(--vscode-button-secondaryForeground);
    border: none;
    border-radius: 3px;
    padding: 5px 10px;
    font-size: 12px;
    cursor: pointer;
    white-space: nowrap;
  }
  button.primary {
    background: var(--vscode-button-background);
    color: var(--vscode-button-foreground);
    font-weight: 600;
  }
  .kv-grid {
    display: grid;
    grid-template-columns: repeat(2, minmax(0, 1fr));
    gap: 8px;
    font-size: 12px;
  }
  .kv-grid .k { display: block; font-size: 10px; opacity: 0.7; text-transform: uppercase; }
  .kv-grid .v { font-weight: 600; }
  .footer {
    position: sticky;
    bottom: 0;
    background: var(--vscode-editor-background);
    border-top: 1px solid var(--vscode-panel-border);
    padding: 12px 0;
    display: flex;
    align-items: center;
    justify-content: flex-end;
    gap: 10px;
  }
</style>
</head>
<body>
  <h1>Felix Verifier &amp; Editor Settings</h1>
  <div class="subtitle">Configure bundled/custom executables, concurrency, memory limits, cache store strategy, and editor rendering.</div>

  <div class="card">
    <h2>1. Verifier Executable (felix)</h2>
    <div class="row">
      <label for="executablePath">felix Executable Path</label>
      <input id="executablePath" type="text" value="${escapeHtml(cfg.executablePath)}" placeholder="(Auto: bundled bin/&lt;target&gt;/felix)" />
      <button data-action="browseFile" data-key="executablePath">Browse…</button>
      <button data-action="resetKey" data-key="executablePath">Auto</button>
    </div>
    <div class="resolved">Active: ${escapeHtml(felix ? `${felix.executable} [${felix.source}]` : 'NOT FOUND')}</div>
  </div>

  <div class="card">
    <h2>2. Concurrency &amp; Memory Limits</h2>
    <div class="grid-2">
      <div class="field">
        <label for="moduleJobs">Module Workers (<code>--module-jobs</code>)</label>
        <input id="moduleJobs" type="number" min="0" max="1024" step="1" placeholder="Automatic" value="${Number(cfg.moduleJobs) || ''}" />
        <span class="hint">Leave empty or set 0 for automatic scheduling. Set 1 for serial verification or enter a worker limit.</span>
      </div>
      <div class="field">
        <label for="atpTotalMib">Solver Pipeline Budget (MiB, <code>FELIX_ATP_TOTAL_BYTES</code>)</label>
        <input id="atpTotalMib" type="number" min="0" step="any" placeholder="Automatic" value="${atpTotalMib || ''}" />
        <span class="hint">Leave empty or set 0 to inherit the environment or use automatic sizing. A fixed budget for pending solver requests must fit one module (typically 128 MiB).</span>
      </div>
    </div>
    <label class="check-item"><input id="showModuleTimeline" type="checkbox" ${cfg.showModuleTimeline ? 'checked' : ''} /> Show detailed per-module timings in Felix Output</label>
  </div>

  <div class="card">
    <h2>3. Verification Cache</h2>
    <div class="row">
      <label for="storeStrategy">Store Strategy</label>
      <select id="storeStrategy">
        <option value="autoDetectWorkspace" ${cfg.storeStrategy === 'autoDetectWorkspace' ? 'selected' : ''}>Auto-detect &lt;workspace&gt;/.cache/store (fallback to VS Code globalStorage)</option>
        <option value="workspace" ${cfg.storeStrategy === 'workspace' ? 'selected' : ''}>Always use &lt;workspace&gt;/.cache/store</option>
        <option value="globalStorage" ${cfg.storeStrategy === 'globalStorage' ? 'selected' : ''}>Always use VS Code globalStorage (isolated)</option>
      </select>
    </div>
    <div class="row">
      <label for="storeDirectory">Custom Store Override</label>
      <input id="storeDirectory" type="text" value="${escapeHtml(cfg.storeDirectory)}" placeholder="(Optional: overrides storeStrategy)" />
      <button data-action="browseStoreFolder">Browse…</button>
      <button data-action="resetKey" data-key="storeDirectory">Auto</button>
    </div>
    <div class="resolved">Active Store: ${escapeHtml(ws.storeDir)} [${escapeHtml(ws.storeSource)}]</div>
    <div class="row" style="margin-top:8px; margin-bottom:4px;">
      <button id="scanStore" data-action="scanStore">Scan Cache Size</button>
      <button data-action="revealStore">Reveal Cache Folder</button>
    </div>
    <div id="storeStats" class="kv-grid"></div>
    <div id="storeNote" class="hint" role="status">Felix can resume from verified declarations in the last successful version or a draft. Both share proof blocks. Scanning is read-only.</div>
  </div>

  <div class="card">
    <h2>4. Editor, Lexicon Symbols &amp; Preview</h2>
    <div class="checks" style="margin-bottom:10px;">
      <label class="check-item"><input id="inlineSymbolsEnabled" type="checkbox" ${inlineEnabled ? 'checked' : ''} /> Inline <code>lexicon.tsv</code> symbols (click to edit)</label>
      <label class="check-item"><input id="compactSimpleSubscripts" type="checkbox" ${compactSub ? 'checked' : ''} /> Compact simple bracket subscripts (<code>\\neutral[G]</code> → <code>1_G</code>)</label>
      <label class="check-item"><input id="autoSaveBeforeVerify" type="checkbox" ${cfg.autoSaveBeforeVerify ? 'checked' : ''} /> Auto-save dirty <code>.tex</code> before verify</label>
      <label class="check-item"><input id="verifyOnSave" type="checkbox" ${cfg.verifyOnSave ? 'checked' : ''} /> Auto-verify on save</label>
      <label class="check-item"><input id="previewAutoUpdate" type="checkbox" ${previewAuto ? 'checked' : ''} /> Auto-refresh MathML preview on save</label>
      <label class="check-item"><input id="forceEnableForAllTex" type="checkbox" ${cfg.forceEnableForAllTex ? 'checked' : ''} /> Force enable for all <code>.tex</code> files</label>
    </div>
    <div class="row" style="margin-bottom:0;">
      <label for="inlineSymbolsRevealMode">Cursor Reveal Mode</label>
      <select id="inlineSymbolsRevealMode">
        <option value="token" ${revealMode === 'token' ? 'selected' : ''}>Token only (expand just the symbol under cursor)</option>
        <option value="line" ${revealMode === 'line' ? 'selected' : ''}>Whole line (expand all symbols on cursor line)</option>
      </select>
    </div>
  </div>

  <div class="card" id="aiPanel">
    <h2>5. AI inline completions · OpenAI compatible</h2>
    <div class="row"><label for="aiService">Service</label>
      <select id="aiService">${Object.entries(services).map(([id,s]) =>
        '<option value="' + id + '">' + escapeHtml(s.label) + '</option>').join('')}</select>
    </div>
    <div class="row"><label for="aiBase">Base URL</label><input type="text" id="aiBase" value="${escapeHtml(ai.baseUrl)}" /></div>
    <p class="hint" id="aiServiceHint"></p>
    <div class="row">
      <label for="aiSetKey">API key</label>
      <div id="aiKeys">
        <button id="aiSetKey" data-ai="setKey">${hasKey ? 'Replace' : 'Set'} API key</button>
        <button id="aiClearKey" data-ai="clearKey" ${hasKey ? '' : 'disabled'}>Clear key</button>
        <span role="status" id="aiKeyState" class="hint">${hasKey ? 'Key saved for this URL' : 'No key saved'}</span>
      </div>
    </div>
    <div class="row"><label for="aiModel">Model ID</label><input type="text" id="aiModel" list="aiModels" value="${escapeHtml(ai.model)}" /></div>
    <datalist id="aiModels"></datalist>
    <div id="aiRouterOptions" hidden>
      <div class="row"><label for="aiRouterProvider">OpenRouter provider</label>
        <input type="text" id="aiRouterProvider" list="aiRouterProviders" placeholder="Automatic" value="${escapeHtml(ai.openRouterProvider ?? '')}" />
        <datalist id="aiRouterProviders">
          <option value="pearl-research/fp8"></option>
          <option value="darkbloom/int4"></option>
          <option value="relace/fp4"></option>
          <option value="inferact-vllm"></option>
          <option value="cohere/fp8"></option>
          <option value="stepfun/fp8"></option>
        </datalist>
      </div>
      <p class="hint">Leave blank to let OpenRouter choose any available provider. Enter a provider slug to use only that route, with no fallback. Check that it serves your model.</p>
    </div>
    <div class="row"><label for="aiDelay">Typing delay (ms)</label><input type="number" min="100" max="5000" id="aiDelay" value="${ai.delayMs}" /></div>
    <div class="row"><label for="aiTimeout">Response timeout (ms)</label><input type="number" min="500" max="60000" id="aiTimeout" value="${ai.timeoutMs}" /></div>
    <div class="row"><label for="aiTokens">Output token limit</label><input type="number" min="16" max="2048" id="aiTokens" value="${ai.maxTokens}" /></div>
    <div class="row" id="aiProtocolRow" hidden>
      <label for="aiProtocol">Thinking parameter</label>
      <select id="aiProtocol">${Object.entries(customModes).map(([id,label]) =>
        '<option value="' + id + '"' + (ai.customThinking === id ? ' selected' : '') + '>' + escapeHtml(label) + '</option>').join('')}</select>
    </div>
    <div id="aiThinkingOptions" hidden>
      <label class="check-item"><input type="checkbox" id="aiThinking" ${ai.thinking ? 'checked' : ''} /> Enable thinking</label>
      <p class="hint" id="aiThinkingHint"></p>
    </div>
    <p id="aiManaged" class="hint" hidden>Server controls thinking. Felix sends no reasoning parameters.</p>
    <label class="check-item"><input type="checkbox" id="aiEnabled" ${ai.enabled ? 'checked' : ''} /> Enable AI suggestions in Felix documents</label>
    <p class="hint">Enabling sends text near the cursor, proof information and selected library excerpts to this endpoint. API charges may apply. AI settings are user-only.</p>
    <div class="row" style="flex-wrap:wrap">
      <button class="primary" data-ai="saveAI">Save AI settings</button>
      <button id="aiTest" data-ai="test">Test connection</button>
      <span id="aiSaveHint" class="hint" hidden>Save AI settings before testing the new URL.</span>
    </div>
  </div>
  <div class="footer">
    ${hasWorkspace ? '<button data-action="save" data-scope="workspace">Save to Workspace</button>' : ''}
    <button class="primary" data-action="save" data-scope="global">Save Settings (User)</button>
  </div>

  <script nonce="${nonce}" src="${formScript}"></script>
  <script nonce="${nonce}">
    const vscode = acquireVsCodeApi();
    const scanStore = document.getElementById('scanStore');
    const storeNote = document.getElementById('storeNote');
    const storeStats = document.getElementById('storeStats');
    window.addEventListener('message', ({data}) => {
      if (data?.type !== 'storeStats') return;
      scanStore.disabled = false;
      storeNote.textContent = data.note;
      storeStats.replaceChildren();
      for (const [label, value] of data.rows) {
        const row = document.createElement('div');
        const key = document.createElement('span');
        key.className = 'k';
        key.textContent = label;
        const size = document.createElement('span');
        size.className = 'v';
        size.textContent = value;
        row.append(key, size);
        storeStats.append(row);
      }
    });
    const baseUrlField = document.getElementById('aiBase');
    const keyState = document.getElementById('aiKeyState');
    const setKey = document.getElementById('aiSetKey');
    const clearKey = document.getElementById('aiClearKey');
    let keyTimer;
    function refreshKey() {
      clearTimeout(keyTimer);
      clearKey.disabled = true;
      setKey.disabled = false;
      setKey.textContent = 'Set API key';
      keyState.textContent = 'Checking…';
      keyTimer = setTimeout(() => vscode.postMessage({
        type: 'ai', action: 'keyStatus', baseUrl: baseUrlField.value.trim()
      }), 150);
    }
    document.getElementById('aiService').addEventListener('change', refreshKey);
    baseUrlField.addEventListener('input', refreshKey);
    window.addEventListener('message', ({data}) => {
      if (data?.type !== 'keyStatus' || data.baseUrl !== baseUrlField.value.trim()) return;
      setKey.disabled = !!data.invalid;
      setKey.textContent = data.hasKey ? 'Replace API key' : 'Set API key';
      clearKey.disabled = !data.hasKey;
      keyState.textContent = data.invalid ? 'Enter a valid Base URL' :
        data.hasKey ? 'Key saved for this URL' : 'No key saved';
    });
    function collectValues() {
      return {
        executablePath: document.getElementById('executablePath').value,
        storeStrategy: document.getElementById('storeStrategy').value,
        storeDirectory: document.getElementById('storeDirectory').value,
        moduleJobs: Number(document.getElementById('moduleJobs').value),
        atpTotalMib: Number(document.getElementById('atpTotalMib').value),
        showModuleTimeline: document.getElementById('showModuleTimeline').checked,
        autoSaveBeforeVerify: document.getElementById('autoSaveBeforeVerify').checked,
        verifyOnSave: document.getElementById('verifyOnSave').checked,
        forceEnableForAllTex: document.getElementById('forceEnableForAllTex').checked,
        inlineSymbolsEnabled: document.getElementById('inlineSymbolsEnabled').checked,
        inlineSymbolsRevealMode: document.getElementById('inlineSymbolsRevealMode').value,
        compactSimpleSubscripts: document.getElementById('compactSimpleSubscripts').checked,
        previewAutoUpdate: document.getElementById('previewAutoUpdate').checked,
      };
    }
    document.addEventListener('click', (ev) => {
      const aiAction = ev.target.closest('[data-ai]')?.dataset.ai;
      if (aiAction) {
        vscode.postMessage({
          type: 'ai', action: aiAction, baseUrl: document.getElementById('aiBase').value,
          model: document.getElementById('aiModel').value, delayMs: document.getElementById('aiDelay').value,
          openRouterProvider: document.getElementById('aiRouterProvider').value,
          thinking: document.getElementById('aiThinking').checked,
          customThinking: document.getElementById('aiProtocol').value,
          timeoutMs: document.getElementById('aiTimeout').value, maxTokens: document.getElementById('aiTokens').value,
          enabled: document.getElementById('aiEnabled').checked,
        });
        return;
      }
      const btn = ev.target.closest('[data-action]');
      if (!btn) return;
      const action = btn.getAttribute('data-action');
      if (action === 'scanStore') {
        scanStore.disabled = true;
        storeNote.textContent = 'Scanning the active cache…';
        storeStats.replaceChildren();
      }
      if (action === 'save') {
        if (!document.getElementById('moduleJobs').reportValidity() ||
            !document.getElementById('atpTotalMib').reportValidity()) return;
        vscode.postMessage({ type: 'save', scope: btn.getAttribute('data-scope'), values: collectValues() });
      } else if (action === 'browseFile' || action === 'resetKey') {
        vscode.postMessage({ type: action, key: btn.getAttribute('data-key') });
      } else {
        vscode.postMessage({ type: action });
      }
    });
  </script>
</body>
</html>`;
  }

  public dispose(): void {
    this.panel?.dispose();
  }
}
