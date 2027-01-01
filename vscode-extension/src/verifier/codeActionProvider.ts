import * as vscode from 'vscode';
import type { FelixDiagnosticStore } from './diagnosticMapper';
import { fileKey } from './snapshots';
import { prepareProposal } from './trial';

export class FelixCodeActionProvider implements vscode.CodeActionProvider {
  public static readonly providedCodeActionKinds = [vscode.CodeActionKind.QuickFix];

  constructor(private readonly store: FelixDiagnosticStore) {}

  provideCodeActions(
    document: vscode.TextDocument,
    range: vscode.Range | vscode.Selection,
    _context: vscode.CodeActionContext,
  ): vscode.CodeAction[] {
    const entries = this.store.getEntriesForUri(document.uri);
    if (document.isDirty || entries.length === 0) {
      return [];
    }
    const text = document.getText();
    const actions: vscode.CodeAction[] = [];

    for (const entry of entries) {
      if (!entry.diagnostic.range.intersection(range)) {
        continue;
      }
      for (const s of entry.record.suggestions) {
        const owner = this.store.suggestionOwner(s);
        if (!owner || fileKey(document.fileName) !== fileKey(s.edit_range.path)
            || !prepareProposal(owner, s, text)) {
          continue;
        }

        const quickFix = new vscode.CodeAction(
          `Felix: Replace '${s.original}' with '${s.replacement}' (${s.basis})`,
          vscode.CodeActionKind.QuickFix,
        );
        quickFix.diagnostics = [entry.diagnostic];
        quickFix.isPreferred = actions.length === 0;
        // Revalidate at invocation. A precomputed WorkspaceEdit could outlive
        // the verification that produced it.
        quickFix.command = {command: 'felix.applySuggestion', title: quickFix.title, arguments: [s]};
        actions.push(quickFix);

        const trialAction = new vscode.CodeAction(
          `Felix: Trial-verify '${s.replacement}' before applying`,
          vscode.CodeActionKind.QuickFix,
        );
        trialAction.diagnostics = [entry.diagnostic];
        trialAction.command = {
          command: 'felix.trialSuggestion',
          title: 'Trial-verify suggestion',
          arguments: [entry.entryPath, s],
        };
        actions.push(trialAction);
      }
    }
    return actions;
  }
}
