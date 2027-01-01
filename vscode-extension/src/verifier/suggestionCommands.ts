import type * as vscode from 'vscode';
import { utf8ByteRangeToRange } from '../core/utf8Mapper';
import type { FelixDiagnosticStore } from './diagnosticMapper';
import type { FelixSuggestion } from './protocol';
import type { VerificationRunner, VerificationResult } from './verificationRunner';
import { fileKey } from './snapshots';
import { prepareProposal, proposalIsCurrent } from './trial';

export class SuggestionCommands {
  private readonly latest = new WeakMap<VerificationResult, symbol>();

  constructor(
    private readonly host: typeof vscode,
    private readonly store: FelixDiagnosticStore,
    private readonly runner: VerificationRunner,
  ) {}

  private readonly openSources = () => this.host.workspace.textDocuments.filter(d => d.uri.scheme === 'file');

  readonly apply = async (s: FelixSuggestion): Promise<void> => {
    const vscode = this.host;
    const owner = this.store.suggestionOwner(s);
    if (!owner) {
      vscode.window.showWarningMessage('Felix suggestion has expired. Verify the original entry again.');
      return;
    }
    await this.edit(owner, s, () => this.store.getLastResult(owner.entryPath) === owner);
  };

  readonly trial = async (entry: string, s: FelixSuggestion): Promise<void> => {
    const vscode = this.host;
    const owner = this.store.suggestionOwner(s);
    if (!owner?.complete.source_graph_id || fileKey(owner.entryPath) !== fileKey(entry)) {
      vscode.window.showWarningMessage('Felix trial has expired. Verify the original entry again.');
      return;
    }
    // The same candidate may be invoked twice, or another one tried while
    // the first notification is still visible. Only the newest may apply.
    const ticket = Symbol();
    this.latest.set(owner, ticket);
    await vscode.window.withProgress({
      location: vscode.ProgressLocation.Notification,
      title: `Felix: Trial-verifying '${s.replacement}'...`,
      cancellable: true,
    }, async (_progress, token) => {
      const current = () => !token.isCancellationRequested && this.latest.get(owner) === ticket
        && this.store.getLastResult(owner.entryPath) === owner;
      try {
        const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(s.edit_range.path));
        if (!current()) return;
        const proposal = !doc.isDirty && prepareProposal(owner, s, doc.getText());
        if (!proposal) {
          vscode.window.showWarningMessage('Felix trial has expired. Save and verify the original entry again.');
          return;
        }
        const {original, replacement} = proposal.suggestion;
        const c = await this.runner.runTrial(proposal, token);
        if (!current()) return;
        if (c.outcome !== 'verified_for_snapshot') {
          vscode.window.showWarningMessage(
            `Felix trial did not verify '${replacement}' (outcome: ${c.outcome}).`,
          );
          return;
        }
        if (!await proposalIsCurrent(proposal, current, this.openSources) || !current()) {
          if (current()) vscode.window.showWarningMessage('Felix trial sources changed. Save and verify again.');
          return;
        }
        const pick = await vscode.window.showInformationMessage(
          `Felix trial PASSED for '${original}' → '${replacement}' (${c.timing.wall_ms}ms). Apply edit?`,
          'Apply Edit', 'Dismiss',
        );
        if (pick === 'Apply Edit' && current()) await this.edit(owner, proposal.suggestion, current);
      } catch (err) {
        if (current()) vscode.window.showErrorMessage(`Felix trial failed: ${String(err)}`);
      }
    });
  };

  private async edit(owner: VerificationResult, s: FelixSuggestion, current: () => boolean): Promise<void> {
    const vscode = this.host;
    // No precomputed WorkspaceEdit may survive a prompt, a reopened document,
    // or the wait for a disk scan. Only use the text checked at invocation.
    const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(s.edit_range.path));
    if (!current()) return;
    const text = doc.getText();
    const version = doc.version;
    const proposal = prepareProposal(owner, s, text);
    const live = () => current() && !doc.isClosed && !doc.isDirty && version === doc.version;
    if (!proposal || !await proposalIsCurrent(proposal, live, this.openSources) || !live()) {
      if (current()) vscode.window.showWarningMessage('Felix suggestion is stale. Save and verify again.');
      return;
    }
    const r = utf8ByteRangeToRange(text, proposal.start, proposal.end);
    const {original, replacement} = proposal.suggestion;
    const edit = new vscode.WorkspaceEdit();
    edit.replace(doc.uri, new vscode.Range(
      new vscode.Position(r.start.line, r.start.character),
      new vscode.Position(r.end.line, r.end.character),
    ), replacement);
    if (await vscode.workspace.applyEdit(edit)) {
      vscode.window.showInformationMessage(
        `Felix: Replaced '${original}' with '${replacement}'. Click ▶ to re-verify.`,
      );
    } else if (current()) {
      vscode.window.showWarningMessage('Felix could not apply the suggestion. Save and verify again.');
    }
  }
}
