import fs from 'node:fs';
import path from 'node:path';
import * as vscode from 'vscode';
import type { FelixPreviewPanel } from '../preview/previewPanel';
import type { FelixProofViewProvider } from '../views/proofViewProvider';
import type { FelixStatusBar } from '../views/statusBar';
import { readFelixConfig, resolveFelixBinary } from '../runtime/binaryResolver';
import type { FelixDiagnosticStore } from './diagnosticMapper';
import type { VerificationRunner, VerificationResult } from './verificationRunner';
import { fileKey, type Request } from './snapshots';
import { matchesDisk, SourceWatches } from './sourceWatches';

export class LiveViews implements vscode.Disposable {
  private readonly watchers = new Map<string, vscode.FileSystemWatcher>();
  private readonly binaryListeners = new Map<string, () => void>();
  private readonly pending = new Map<string, Request>();
  private readonly sources = new SourceWatches(file => this.changed(file, 'disk'));

  constructor(
    private readonly context: vscode.ExtensionContext,
    private readonly runner: VerificationRunner,
    private readonly store: FelixDiagnosticStore,
    private readonly status: FelixStatusBar,
    private readonly proof: FelixProofViewProvider,
    private readonly preview: FelixPreviewPanel,
  ) {
    this.watch('**/*.[tT][eE][xX]');
    context.subscriptions.push(vscode.window.onDidChangeWindowState(state => {
      if (state.focused) void this.recheckActive();
    }));
  }

  private async recheckActive(): Promise<void> {
    const entry = vscode.window.activeTextEditor?.document.fileName;
    if (!entry) return;
    const result = this.store.getLastResult(entry);
    if (!result?.complete.source_files?.length) return;
    const current = () => this.store.getLastResult(entry) === result;
    if (!await matchesDisk(result.complete.source_files, current) && current()) this.changed(entry);
  }

  private watch(pattern: vscode.GlobPattern): void {
    const key = typeof pattern === 'string' ? pattern : pattern.baseUri.toString();
    if (this.watchers.has(key)) return;
    const watcher = vscode.workspace.createFileSystemWatcher(pattern);
    this.watchers.set(key, watcher);
    watcher.onDidChange(uri => this.changed(uri.fsPath, 'disk'));
    // A new higher priority import or prelude can change the closure even
    // though the new file is absent from the old list.
    watcher.onDidCreate(() => this.changed());
    watcher.onDidDelete(() => this.changed());
  }

  private watchOutsideWorkspace(files: [string, string][]): void {
    for (const [file] of files) {
      if (!vscode.workspace.getWorkspaceFolder(vscode.Uri.file(file))) {
        this.watch(new vscode.RelativePattern(vscode.Uri.file(path.dirname(file)), '*.[tT][eE][xX]'));
      }
    }
  }

  private watchRuntime(): void {
    const binary = resolveFelixBinary(this.context, readFelixConfig());
    if (!binary) return;
    for (const name of [binary.executable, ...(binary.target
        ? [path.join(this.context.extensionPath, 'bin', binary.target, path.basename(binary.executable))]
        : [])]) {
      if (this.binaryListeners.has(name)) continue;
      const cb = () => this.resetRuntime();
      fs.watchFile(name, {interval: 500, persistent: false}, cb);
      this.binaryListeners.set(name, cb);
    }
  }

  resetRuntime(): void {
    this.changed();
    this.runner.cancelAll();
    for (const [name, listener] of this.binaryListeners) fs.unwatchFile(name, listener);
    this.binaryListeners.clear();
  }

  active(entry: string): boolean {
    const doc = vscode.window.activeTextEditor?.document;
    return !!doc && doc.uri.scheme === 'file' && fileKey(doc.fileName) === fileKey(entry);
  }

  showActive(): void {
    const file = vscode.window.activeTextEditor?.document.fileName;
    const result = file && this.store.getLastResult(file);
    if (result) {
      this.proof.setResult(result);
      this.status.setResult(result);
    } else if (file && this.pending.has(fileKey(file))) {
      this.proof.setRunning(file);
      this.status.setRunning();
    } else {
      this.proof.setIdle();
      this.status.setIdle();
    }
  }

  changed(file?: string, event?: 'edit' | 'disk'): void {
    const revoked = this.store.revoke(file, event);
    for (const entry of revoked) {
      this.runner.cancelVerification(entry);
      this.sources.remove(entry);
      this.preview.invalidate(entry);
      this.pending.delete(entry);
    }
    this.preview.sourceChanged(file);
    if (!file || revoked.some(key => this.active(key))) this.showActive();
  }

  begin(entry: string): Request {
    this.watchRuntime();
    this.watchOutsideWorkspace([[entry, '']]);
    const ticket = this.store.begin(entry, this.runner.runtimeIdentity());
    this.sources.remove(ticket.entry);
    this.pending.set(ticket.entry, ticket);
    this.preview.invalidate(entry);
    this.showActive();
    return ticket;
  }

  async publish(ticket: Request, result: VerificationResult): Promise<boolean> {
    if (!this.store.current(ticket)) return false;
    const files = result.complete.source_files ?? [];
    this.watchOutsideWorkspace(files);
    this.sources.add(ticket.entry, files.map(([name]) => name));
    if (!await this.store.checkDisk(ticket, result)) {
      if (!this.store.current(ticket)) return false;
      throw new Error('Verification sources changed. Save and verify again.');
    }
    if (!this.store.current(ticket)) return false;
    if (!this.store.publish(ticket, result, this.runner.runtimeIdentity())) {
      throw new Error('Verification is stale or lacks a source graph. Save and verify with a current Felix build.');
    }
    this.pending.delete(ticket.entry);
    if (this.active(ticket.entry)) this.showActive();
    this.preview.scheduleRefresh(ticket.entry, 100);
    return true;
  }

  failed(ticket: Request): boolean {
    if (!this.store.current(ticket)) return false;
    this.store.abandon(ticket);
    this.sources.remove(ticket.entry);
    this.pending.delete(ticket.entry);
    return this.active(ticket.entry);
  }

  dispose(): void {
    this.store.clear();
    this.pending.clear();
    this.sources.dispose();
    for (const watcher of this.watchers.values()) watcher.dispose();
    for (const [name, listener] of this.binaryListeners) fs.unwatchFile(name, listener);
  }
}
