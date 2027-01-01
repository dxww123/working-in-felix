import path from 'node:path';
import * as vscode from 'vscode';
import { readFelixConfig } from './runtime/binaryResolver';
import { isFelixDocument } from './runtime/workspaceResolver';
import type { VerificationMode } from './verifier/protocol';
import { VerificationRunner } from './verifier/verificationRunner';
import { SuggestionCommands } from './verifier/suggestionCommands';
import { LiveViews } from './verifier/liveViews';
import type { Request } from './verifier/snapshots';
import { FelixDiagnosticStore } from './verifier/diagnosticMapper';
import { FelixCodeActionProvider } from './verifier/codeActionProvider';
import { FelixStatusBar } from './views/statusBar';
import { FelixProofViewProvider } from './views/proofViewProvider';
import { FelixSearchViewProvider } from './views/searchViewProvider';
import { FelixSettingsPanel } from './views/settingsPanel';
import {
  FelixLexiconRegistry,
  InlineConcealController,
} from './lexicon/inlineConcealProvider';
import { FelixLexiconHoverProvider } from './lexicon/lexiconHoverProvider';
import { FelixPreviewPanel } from './preview/previewPanel';
import { FelixSearchManager } from './search/searchManager';
import { openQuickPickCommandSearch } from './search/quickPickSearch';
import { FelixCompletionProvider } from './search/completionProvider';
import { InlineProvider } from './ai/inlineProvider';

export function activate(context: vscode.ExtensionContext): void {
  const output = vscode.window.createOutputChannel('Felix Proof Assistant');
  const runner = new VerificationRunner(context, output);
  const diagnosticStore = new FelixDiagnosticStore();
  const statusBar = new FelixStatusBar();
  const lexiconRegistry = new FelixLexiconRegistry(output);
  const concealController = new InlineConcealController(lexiconRegistry);
  const searchManager = new FelixSearchManager(context, output);
  const inline = new InlineProvider(context, searchManager, diagnosticStore, output);
  const searchViewProvider = new FelixSearchViewProvider(searchManager);
  const previewPanel = new FelixPreviewPanel(
    context,
    output,
    lexiconRegistry,
    diagnosticStore,
  );
  const settingsPanel = new FelixSettingsPanel(context, () => {
    concealController.syncConfig();
    updateStatusBarVisibility(vscode.window.activeTextEditor);
  });

  const revealSpan = async (filePath: string, line: number, col: number) => {
    const uri = vscode.Uri.file(path.resolve(filePath));
    const doc = await vscode.workspace.openTextDocument(uri);
    const editor = await vscode.window.showTextDocument(doc);
    const pos = new vscode.Position(Math.max(0, line - 1), Math.max(0, col - 1));
    editor.selection = new vscode.Selection(pos, pos);
    editor.revealRange(new vscode.Range(pos, pos), vscode.TextEditorRevealType.InCenter);
  };

  const suggestions = new SuggestionCommands(vscode, diagnosticStore, runner);
  const proofViewProvider = new FelixProofViewProvider(
    suggestions.apply,
    suggestions.trial,
    revealSpan,
  );
  const views = new LiveViews(
    context, runner, diagnosticStore, statusBar, proofViewProvider, previewPanel,
  );

  const savingForVerification = new Set<vscode.TextDocument>();
  const verifyDocument = async (
    editor: vscode.TextEditor | undefined,
    mode: VerificationMode = 'normal',
  ) => {
    if (!editor || editor.document.uri.scheme !== 'file') {
      vscode.window.showWarningMessage('Felix: Open a saved .tex file to verify.');
      return;
    }
    if (!editor.document.fileName.toLowerCase().endsWith('.tex')) {
      vscode.window.showWarningMessage('Felix: Active file is not a .tex file.');
      return;
    }
    const cfg = readFelixConfig();
    if (editor.document.isDirty) {
      if (!cfg.autoSaveBeforeVerify) {
        const pick = await vscode.window.showInformationMessage(
          'Felix verifies the file on disk. Save changes first?',
          'Save & Verify',
          'Cancel',
        );
        if (pick !== 'Save & Verify') return;
      }
      // A manual run already covers this save, including replay and cold checks.
      savingForVerification.add(editor.document);
      try {
        if (!await editor.document.save()) {
          vscode.window.showWarningMessage('Felix: Could not save file before verification.');
          return;
        }
      } finally {
        savingForVerification.delete(editor.document);
      }
    }

    const filePath = editor.document.fileName;
    if (editor.document.isDirty) return;

    await vscode.window.withProgress(
      {
        location: vscode.ProgressLocation.Notification,
        title: 'Felix: ' + ({
          normal: 'Verifying', replay: 'Replaying proof certificates for', fresh: 'Reproving',
        })[mode] + ' ' + path.basename(filePath),
        cancellable: true,
      },
      async (progress, token) => {
        let request: Request | undefined;
        try {
          const current = views.begin(filePath);
          request = current;
          const rememberSnapshot = inline.verificationStarted(editor.document);
          const result = await runner.verifyFile(filePath, {
            mode,
            token,
            onProgress: (ev) => {
              if (!diagnosticStore.current(current) || !views.active(filePath)) return;
              statusBar.setRunning(ev);
              const label = `[${ev.current}/${ev.total}] ${path.basename(ev.modulePath)}`;
              progress.report({ message: label });
              proofViewProvider.setRunning(filePath, label);
            },
          });

          if (await views.publish(current, result)) rememberSnapshot();
        } catch (err) {
          if (request && !views.failed(request)) return;
          const msg = err instanceof Error ? err.message : String(err);
          if (msg.includes('cancelled') || msg.includes('Superseded')) {
            statusBar.setIdle(concealController.isEnabled());
            proofViewProvider.setIdle();
          } else {
            statusBar.setError(msg);
            proofViewProvider.setError(msg);
            vscode.window
              .showErrorMessage(`Felix: ${msg}`, 'Show Output')
              .then((choice) => {
                if (choice === 'Show Output') output.show(true);
              });
          }
        }
      },
    );
  };

  const updateStatusBarVisibility = (editor: vscode.TextEditor | undefined) => {
    if (editor && isFelixDocument(editor.document, readFelixConfig())) {
      statusBar.show();
    } else {
      statusBar.hide();
    }
  };

  // Commands
  context.subscriptions.push(
    views,
    output,
    runner,
    diagnosticStore,
    statusBar,
    lexiconRegistry,
    concealController,
    searchManager,
    searchViewProvider,
    previewPanel,
    settingsPanel,
    vscode.window.registerWebviewViewProvider(
      FelixProofViewProvider.viewType,
      proofViewProvider,
      { webviewOptions: { retainContextWhenHidden: true } },
    ),
    vscode.window.registerWebviewViewProvider(
      FelixSearchViewProvider.viewType,
      searchViewProvider,
      { webviewOptions: { retainContextWhenHidden: true } },
    ),
    vscode.languages.registerCodeActionsProvider(
      { scheme: 'file', pattern: '**/*.tex' },
      new FelixCodeActionProvider(diagnosticStore),
      { providedCodeActionKinds: FelixCodeActionProvider.providedCodeActionKinds },
    ),
    vscode.languages.registerHoverProvider(
      { scheme: 'file', pattern: '**/*.tex' },
      new FelixLexiconHoverProvider(lexiconRegistry),
    ),
    vscode.languages.registerCompletionItemProvider(
      { scheme: 'file', pattern: '**/*.tex' },
      new FelixCompletionProvider(searchManager),
      ...FelixCompletionProvider.triggerCharacters,
    ),
    vscode.commands.registerCommand('felix.verifyCurrentFile', () =>
      verifyDocument(vscode.window.activeTextEditor),
    ),
    vscode.commands.registerCommand('felix.verifyCurrentFileReplay', () =>
      verifyDocument(vscode.window.activeTextEditor, 'replay'),
    ),
    vscode.commands.registerCommand('felix.verifyCurrentFileFresh', () =>
      verifyDocument(vscode.window.activeTextEditor, 'fresh'),
    ),
    vscode.commands.registerCommand('felix.openPreview', async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || !editor.document.fileName.toLowerCase().endsWith('.tex')) {
        vscode.window.showWarningMessage('Felix: Open a .tex file to preview.');
        return;
      }
      if (editor.document.isDirty) {
        await editor.document.save();
      }
      await previewPanel.openForFile(editor.document.fileName);
    }),
    vscode.commands.registerCommand('felix.toggleInlineSymbols', () => {
      const next = concealController.toggle();
      vscode.window.setStatusBarMessage(
        `Felix inline lexicon symbols: ${next ? 'ON' : 'OFF'}`,
        2500,
      );
    }),
    vscode.commands.registerCommand('felix.showOutput', () => output.show(true)),
    vscode.commands.registerCommand('felix.openSettingsPanel', () => settingsPanel.open()),
    vscode.commands.registerCommand('felix.searchCommands', (initialQuery?: string) =>
      openQuickPickCommandSearch(
        searchManager,
        (q) => searchViewProvider.focusWithQuery(q),
        typeof initialQuery === 'string' ? initialQuery : '',
      ),
    ),
    vscode.commands.registerCommand('felix.focusSearchView', (query?: string) =>
      searchViewProvider.focusWithQuery(typeof query === 'string' ? query : undefined),
    ),
    vscode.commands.registerCommand('felix.rebuildSearchIndex', async () => {
      const stats = await vscode.window.withProgress(
        {
          location: vscode.ProgressLocation.Notification,
          title: 'Felix: Rebuilding command search index…',
        },
        async () => searchManager.rebuildActiveLibrary(),
      );
      if (stats) {
        vscode.window.showInformationMessage(
          `Felix: Indexed ${stats.totalDocuments.toLocaleString()} commands across ${stats.indexedTexFiles.toLocaleString()} .tex files in ${stats.lastBuildMs}ms.`,
        );
      } else {
        vscode.window.showWarningMessage('Felix: No Felix library detected to index.');
      }
    }),
    vscode.commands.registerCommand('felix.applySuggestion', suggestions.apply),
    vscode.commands.registerCommand('felix.trialSuggestion', suggestions.trial),
  );

  // Editor lifecycle hooks for Stage 1 & Stage 2
  context.subscriptions.push(
    vscode.window.onDidChangeActiveTextEditor((editor) => {
      updateStatusBarVisibility(editor);
      views.showActive();
      if (editor) {
        concealController.updateEditorNow(editor);
      }
      searchViewProvider.refreshVisibility();
    }),
    vscode.window.onDidChangeTextEditorSelection((ev) => {
      // Immediate un-conceal on cursor enter / click!
      concealController.updateEditorNow(ev.textEditor);
      if (ev.textEditor.document.uri.scheme === 'file') {
        const line = ev.selections[0]?.active.line ?? 0;
        proofViewProvider.syncCursor(ev.textEditor.document.fileName, line);
        previewPanel.syncEditorLine(ev.textEditor.document.fileName, line + 1);
      }
    }),
    vscode.window.onDidChangeTextEditorVisibleRanges((ev) => {
      concealController.scheduleUpdate(ev.textEditor, 20);
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => {
      if (ev.contentChanges.length && ev.document.uri.scheme === 'file' &&
          ev.document.fileName.toLowerCase().endsWith('.tex')) {
        views.changed(ev.document.fileName);
      }
      for (const editor of vscode.window.visibleTextEditors) {
        if (editor.document === ev.document) {
          concealController.scheduleUpdate(editor, 40);
        }
      }
    }),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      // A dependency can contain just a definition, with no language hints
      // in its first few lines. Trust the preview's actual import list.
      if (doc.uri.scheme === 'file' && vscode.workspace.getConfiguration('felix')
        .get<boolean>('preview.autoUpdateOnSave', true)) {
        previewPanel.sourceSaved(doc.fileName);
      }
      const cfg = readFelixConfig();
      if (!isFelixDocument(doc, cfg)) return;
      if (cfg.verifyOnSave && !savingForVerification.has(doc)) {
        const editor = vscode.window.visibleTextEditors.find((e) => e.document === doc);
        if (editor) {
          void verifyDocument(editor);
        }
      }
    }),
    vscode.workspace.onDidChangeConfiguration((ev) => {
      if (ev.affectsConfiguration('felix')) views.resetRuntime();
      if (ev.affectsConfiguration('felix.inlineSymbols') || ev.affectsConfiguration('felix.forceEnableForAllTex')) {
        concealController.syncConfig();
        updateStatusBarVisibility(vscode.window.activeTextEditor);
      }
      if (ev.affectsConfiguration('felix.search')) {
        searchManager.syncConfig();
        searchViewProvider.refreshVisibility();
      }
    }),
    lexiconRegistry.onDidReload(() => {
      concealController.refreshAllVisibleEditors();
      const active = vscode.window.activeTextEditor;
      if (active && previewPanel.isOpenFor(active.document.fileName)) {
        previewPanel.scheduleRefresh(active.document.fileName, 100);
      }
    }),
  );

  // Initial pass for already-open editors
  updateStatusBarVisibility(vscode.window.activeTextEditor);
  concealController.refreshAllVisibleEditors();
  const initialLib = searchManager.resolveActiveLibraryRoot().libraryRoot;
  if (initialLib) {
    void searchManager.ensureIndexed(initialLib);
  }
  output.appendLine('[felix-vscode] Activated (Stage 1 + Stage 2 + Command Search ready).');
}

export function deactivate(): void {
  // All resources are cleaned up via context.subscriptions.
}
