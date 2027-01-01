import path from 'node:path';
import * as vscode from 'vscode';
import { setTimeout as delay } from 'node:timers/promises';
import { randomUUID } from 'node:crypto';
import { findFelixLibraryRoot, isFelixDocument } from '../runtime/workspaceResolver';
import { readFelixConfig } from '../runtime/binaryResolver';
import { detectCompletionContext } from '../search/completionCore';
import type { FelixSearchManager } from '../search/searchManager';
import type { FelixDiagnosticStore } from '../verifier/diagnosticMapper';
import { readAI, registerAiSettings, secretId, errorText } from './settings';
import { buildContext, formatPrompt, type Input } from './context';
import { CitationScope, importEdit } from './importPlanner';
import { felixSkill } from './skill';
import { complete } from './client';
import { cleanSuggestion } from './postprocess';

function relative(root: string, file: string): string {
  return path.relative(root, file).replace(/\\/g, '/');
}

function buffers(root: string, current: vscode.TextDocument): Map<string, string> {
  const result = new Map<string, string>();
  for (const doc of vscode.workspace.textDocuments) {
    if (doc !== current && doc.isDirty && doc.uri.scheme === 'file' && doc.fileName.endsWith('.tex')) {
      const file = relative(root, doc.fileName);
      if (!file.startsWith('../') && !path.isAbsolute(file)) result.set(file, doc.getText());
    }
  }
  return result;
}

interface Accepted {
  id: string;
  doc: vscode.TextDocument;
  input: Input;
  insertion: string;
  root: string;
}

export class InlineProvider implements vscode.InlineCompletionItemProvider {
  private readonly status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Right, 49);
  private paused = false;
  private running?: AbortController;
  private cursor?: number;
  private pending?: Accepted;
  private snippet?: { doc: vscode.TextDocument; start: number; end: number };
  private verified?: { doc: vscode.TextDocument; version: number };
  private recent?: { doc: vscode.TextDocument; version: number; offset: number; time: number };
  private epoch = 0;

  constructor(private readonly context: vscode.ExtensionContext,
    private readonly search: FelixSearchManager, private readonly diagnostics: FelixDiagnosticStore,
    private readonly output: vscode.OutputChannel) {
    registerAiSettings(context);
    this.status.command = 'felix.ai.toggle';
    const invalidate = () => {
      this.epoch++;
      this.verified = undefined;
      if (this.running) this.cancel();
    };
    const watcher = vscode.workspace.createFileSystemWatcher('**/*.{tex,tsv}');
    context.subscriptions.push(
      this.status, watcher, watcher.onDidChange(invalidate), watcher.onDidCreate(invalidate),
      watcher.onDidDelete(invalidate),
      vscode.languages.registerInlineCompletionItemProvider({ scheme: 'file', pattern: '**/*.tex' }, this),
      vscode.commands.registerCommand('felix.ai.accept', (id: string) => this.accept(id)),
      vscode.commands.registerCommand('felix.ai.trackSnippet', (uri: vscode.Uri, base: string) => {
        const editor = vscode.window.activeTextEditor;
        if (!editor || editor.document.uri.toString() !== uri.toString()) return;
        const doc = editor.document;
        const text = doc.getText();
        const cursor = doc.offsetAt(editor.selection.start);
        const start = text.lastIndexOf(base, cursor);
        if (start < 0) return;
        const args = /^(?:\{[^{}]*\}|\[[^\[\]]*\])+/.exec(text.slice(start + base.length));
        if (args) this.snippet = { doc, start, end: start + base.length + args[0].length };
        this.cancel();
      }),
      vscode.commands.registerCommand('felix.ai.suggest', async () => {
        if (!readAI().enabled) return vscode.commands.executeCommand('felix.openSettingsPanel');
        if (this.paused) return vscode.window.showWarningMessage('Felix AI is paused. Click Felix AI to resume.');
        this.recent = undefined;
        this.output.appendLine('[AI] Manual trigger requested.');
        return vscode.commands.executeCommand('editor.action.inlineSuggest.trigger');
      }),
      vscode.commands.registerCommand('felix.ai.toggle', () => {
        if (!readAI().enabled) return vscode.commands.executeCommand('felix.openSettingsPanel');
        this.paused = !this.paused;
        this.cancel();
        if (this.paused) void vscode.commands.executeCommand('editor.action.inlineSuggest.hide');
        return undefined;
      }),
      vscode.workspace.onDidChangeConfiguration(e => {
        if (e.affectsConfiguration('felix.ai')) {
          this.recent = undefined;
          this.paused = false;
          this.cancel();
        }
      }),
      context.secrets.onDidChange(e => { if (e.key.startsWith('felix.ai.')) this.cancel(); }),
      vscode.window.onDidChangeActiveTextEditor(() => {
        this.snippet = undefined;
        this.pending = undefined;
        this.cancel();
      }),
      vscode.workspace.onDidChangeTextDocument(e => {
        if (!e.contentChanges.length || !e.document.fileName.endsWith('.tex')) return;
        invalidate();
        const snippet = this.snippet;
        if (snippet?.doc === e.document) {
          for (const c of e.contentChanges) {
            if (c.rangeOffset < snippet.start || c.rangeOffset >= snippet.end) {
              this.snippet = undefined;
              break;
            }
            snippet.end += c.text.length - c.rangeLength;
          }
        }
      }),
      vscode.window.onDidChangeTextEditorSelection(e => {
        if (e.textEditor !== vscode.window.activeTextEditor) return;
        const s = this.snippet;
        const pos = e.textEditor.document.offsetAt(e.textEditor.selection.active);
        if (s && (pos <= s.start || pos >= s.end)) {
          this.snippet = undefined;
        }
        if (this.running && this.cursor !== pos) this.cancel();
      }),
      vscode.workspace.onDidCloseTextDocument(d => {
        if (this.recent?.doc === d) this.recent = undefined;
        if (this.verified?.doc === d) this.verified = undefined;
        if (this.pending?.doc === d) this.pending = undefined;
      }),
      new vscode.Disposable(() => this.running?.abort()),
    );
    this.refresh();
  }

  // Capture before verifyFile starts. An edit while it runs invalidates the result.
  verificationStarted(doc: vscode.TextDocument): () => void {
    const version = doc.version;
    const epoch = ++this.epoch;
    this.verified = undefined;
    return () => {
      if (!doc.isDirty && !doc.isClosed && epoch === this.epoch && version === doc.version) {
        this.verified = { doc, version };
      }
    };
  }

  private refresh(error?: string, note?: string): void {
    const doc = vscode.window.activeTextEditor?.document;
    if (!readAI().enabled || !doc || !isFelixDocument(doc, readFelixConfig())) {
      this.status.hide();
      return;
    }
    this.status.text = (error ? '$(warning)' : this.paused ? '$(debug-pause)' :
      this.running ? '$(sync~spin)' : '$(sparkle)') + ' Felix AI';
    this.status.tooltip = ((error || note) ? (error || note) + '\n' : '') + (this.paused ? 'Resume' : 'Pause') + ' Felix inline suggestions';
    this.status.show();
  }

  private cancel(): void {
    if (this.running) this.recent = undefined;
    this.running?.abort();
    this.running = undefined;
    this.refresh();
  }

  async provideInlineCompletionItems(doc: vscode.TextDocument, pos: vscode.Position,
    info: vscode.InlineCompletionContext, token: vscode.CancellationToken): Promise<vscode.InlineCompletionItem[]> {
    const cfg = readAI();
    const editor = vscode.window.activeTextEditor;
    if (!cfg.enabled || this.paused || !vscode.workspace.isTrusted || !editor ||
      editor.document !== doc || editor.selections.length !== 1 || !editor.selection.isEmpty ||
      !isFelixDocument(doc, readFelixConfig()) || token.isCancellationRequested) return [];
    const line = doc.lineAt(pos.line).text.slice(0, pos.character);
    if (info.selectedCompletionInfo || this.snippet?.doc === doc ||
      (vscode.workspace.getConfiguration('felix').get('completion.enabled', true) && detectCompletionContext(line))) {
      this.cancel();
      return [];
    }
    const { libraryRoot: root } = findFelixLibraryRoot(doc.fileName);
    if (!root) return [];
    const offset = doc.offsetAt(pos);
    const version = doc.version;
    const automatic = info.triggerKind === vscode.InlineCompletionTriggerKind.Automatic;
    if (automatic && this.recent?.doc === doc && this.recent.version === version &&
      this.recent.offset === offset && Date.now() - this.recent.time < 2000) return [];
    this.cancel();
    const controller = new AbortController();
    this.running = controller;
    this.cursor = offset;
    const signal = controller.signal;
    const subscription = token.onCancellationRequested(() => controller.abort());
    const valid = () => !signal.aborted && !token.isCancellationRequested && doc.version === version &&
      !doc.isClosed && vscode.window.activeTextEditor === editor && editor.selections.length === 1 &&
      editor.selection.isEmpty && editor.selection.active.isEqual(pos);
    let failure: string | undefined;
    let note = 'Cancelled or stale.';
    const started = Date.now();
    try {
      if (automatic) await delay(cfg.delayMs, undefined, { signal });
      if (!valid()) return [];
      const library = this.search.getLoadedIndex(root) ?? await this.search.ensureIndexed(root);
      if (library.store.getStats().phase !== 'ready') {
        note = 'Library index is not ready.';
        return [];
      }
      const key = await this.context.secrets.get(secretId(cfg.baseUrl));
      if (!valid()) return [];
      const text = doc.getText();
      const record = this.verified?.doc === doc && this.verified.version === version && !doc.isDirty
        ? this.diagnostics.getEntriesForUri(doc.uri).find(e =>
            e.record.goal && e.record.primary_span && e.diagnostic.range.contains(pos))?.record : undefined;
      const input: Input = { text, offset, file: relative(root, doc.fileName), overrides: buffers(root, doc),
        proof: record?.goal ? { goal: record.goal, bindings: record.bindings, hypotheses: record.hypotheses } : undefined };
      this.refresh();
      const prompt = formatPrompt(buildContext(input, library.store, signal));
      if (!valid()) return [];
      this.recent = { doc, offset, version, time: Date.now() };
      this.output.appendLine('[AI] Request at line ' + (pos.line + 1) + ', column ' + (pos.character + 1));
      const raw = await complete(cfg, key, felixSkill, prompt, signal, (usage, reason) => {
        if (reason === 'length') {
          const thinking = usage.completion_tokens_details?.reasoning_tokens;
          failure = `Reached the ${cfg.maxTokens}-token limit` +
            (thinking ? ` (${thinking} reasoning tokens)` : '') + '. Check Felix AI output settings.';
        }
      });
      if (!valid()) return [];
      const before = text.slice(0, offset);
      const after = text.slice(offset);
      const insertion = cleanSuggestion(raw, before, after);
      if (!insertion) {
        note = raw.trim() ? 'No insertable text after cleanup.' : 'Model returned no text.';
        return [];
      }
      const scope = new CitationScope(library.store, input.file, text, offset, input.overrides);
      const paths = scope.plan(before, insertion, after);
      if (!paths) {
        note = 'Suggestion discarded because a citation could not be resolved safely.';
        return [];
      }
      const item = new vscode.InlineCompletionItem(insertion, new vscode.Range(pos, pos));
      this.pending = undefined;
      if (paths.length) {
        const id = randomUUID();
        this.pending = { id, doc, input, insertion, root };
        item.command = { title: 'Add Felix imports', command: 'felix.ai.accept', arguments: [id] };
      }
      note = 'Suggestion sent to VS Code (' + insertion.length + ' characters).';
      return [item];
    } catch (e) {
      if (!signal.aborted) failure = errorText(e);
      return [];
    } finally {
      subscription.dispose();
      this.output.appendLine('[AI] ' + (failure || note) + ' (' + (Date.now() - started) + ' ms)');
      if (this.running === controller) {
        if (signal.aborted) this.recent = undefined;
        this.running = undefined;
        this.refresh(failure, note);
      }
    }
  }

  private async accept(id: string): Promise<void> {
    const accepted = this.pending;
    if (!accepted || accepted.id !== id) return;
    this.pending = undefined;
    const { doc, input, insertion, root } = accepted;
    const editor = vscode.window.activeTextEditor;
    const store = this.search.getLoadedIndex(root)?.store;
    if (doc.isClosed || editor?.document !== doc || !store) return;
    const text = doc.getText();
    const before = input.text.slice(0, input.offset);
    const after = input.text.slice(input.offset);
    const actual = text.slice(before.length, text.length - after.length);
    const normalize = (s: string) => s.replace(/\r?\n[ \t]*/g, '\n');
    if (!text.startsWith(before) || !text.endsWith(after) || normalize(actual) !== normalize(insertion)) return;
    const scope = new CitationScope(store, input.file, text, before.length, buffers(root, doc));
    const paths = scope.plan(before, actual, after);
    if (!paths) {
      void vscode.window.showWarningMessage('Felix: Imports changed. Please check the accepted references.');
      return;
    }
    if (!paths.length) return;
    const edit = importEdit(text, paths);
    const apply = () => editor.edit(builder => builder.insert(doc.positionAt(edit.offset), edit.text),
      { undoStopBefore: false, undoStopAfter: true });
    const version = doc.version;
    if (!await apply().then(ok => ok, () => false)) {
      const retry = await vscode.window.showWarningMessage('Felix: Missing imports for ' + paths.join(', '), 'Retry imports');
      if (retry && editor === vscode.window.activeTextEditor && doc.version === version) await apply();
    }
  }
}
