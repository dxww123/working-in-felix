import { pathKey } from '../core/paths';
import * as vscode from 'vscode';
import { readFelixConfig } from '../runtime/binaryResolver';
import { findFelixLibraryRoot, isFelixDocument } from '../runtime/workspaceResolver';
import { RenderLexicon } from './lexiconLoader';
import {
  filterConcealedTokens,
  scanConcealableTokens,
  type ConcealableToken,
  type CursorSelectionLike,
} from './inlineScanner';

export class FelixLexiconRegistry implements vscode.Disposable {
  private readonly cache = new Map<string, RenderLexicon>();
  private readonly watchers: vscode.Disposable[] = [];
  private readonly onDidReloadEmitter = new vscode.EventEmitter<string>();
  public readonly onDidReload = this.onDidReloadEmitter.event;

  constructor(private readonly output: vscode.OutputChannel) {
    const watcher = vscode.workspace.createFileSystemWatcher('**/lexicon.tsv');
    const reload = (uri: vscode.Uri) => {
      const key = pathKey(uri.fsPath);
      this.cache.delete(key);
      this.output.appendLine(`[lexicon] Reloaded ${uri.fsPath}`);
      this.onDidReloadEmitter.fire(uri.fsPath);
    };
    watcher.onDidChange(reload);
    watcher.onDidCreate(reload);
    watcher.onDidDelete((uri) => {
      this.cache.delete(pathKey(uri.fsPath));
      this.onDidReloadEmitter.fire(uri.fsPath);
    });
    this.watchers.push(watcher, this.onDidReloadEmitter);
  }

  public getLexiconForFile(filePath: string): RenderLexicon | undefined {
    const { lexiconPath } = findFelixLibraryRoot(filePath);
    if (!lexiconPath) {
      return undefined;
    }
    const key = pathKey(lexiconPath);
    let lex = this.cache.get(key);
    if (!lex) {
      try {
        lex = RenderLexicon.loadFile(lexiconPath);
        this.cache.set(key, lex);
        this.output.appendLine(`[lexicon] Loaded ${lex.size} entries from ${lexiconPath}`);
      } catch (err) {
        this.output.appendLine(`[lexicon] Failed to load ${lexiconPath}: ${String(err)}`);
        return undefined;
      }
    }
    return lex;
  }

  public dispose(): void {
    for (const d of this.watchers) {
      d.dispose();
    }
    this.cache.clear();
  }
}

export class InlineConcealController implements vscode.Disposable {
  private readonly decorationCache = new Map<string, vscode.TextEditorDecorationType>();
  private readonly activeDecorationsByEditor = new Map<string, Set<string>>();
  private readonly timers = new Map<string, NodeJS.Timeout>();
  private enabled: boolean;

  constructor(private readonly lexiconRegistry: FelixLexiconRegistry) {
    this.enabled = vscode.workspace
      .getConfiguration('felix')
      .get<boolean>('inlineSymbols.enabled', true);
  }

  public isEnabled(): boolean {
    return this.enabled;
  }

  public toggle(): boolean {
    this.enabled = !this.enabled;
    this.refreshAllVisibleEditors();
    return this.enabled;
  }

  public syncConfig(): void {
    this.enabled = vscode.workspace
      .getConfiguration('felix')
      .get<boolean>('inlineSymbols.enabled', true);
    this.refreshAllVisibleEditors();
  }

  public refreshAllVisibleEditors(): void {
    for (const editor of vscode.window.visibleTextEditors) {
      this.updateEditorNow(editor);
    }
  }

  public scheduleUpdate(editor: vscode.TextEditor, delayMs = 35): void {
    const key = editor.document.uri.toString();
    const existing = this.timers.get(key);
    if (existing) {
      clearTimeout(existing);
    }
    this.timers.set(
      key,
      setTimeout(() => {
        this.timers.delete(key);
        this.updateEditorNow(editor);
      }, delayMs),
    );
  }

  private getOrCreateDecoration(display: string): vscode.TextEditorDecorationType {
    let dec = this.decorationCache.get(display);
    if (!dec) {
      // Prevent unbounded decoration cache if user edits huge numbers of unique subscripts.
      if (this.decorationCache.size > 400) {
        this.clearAllDecorations();
      }
      dec = vscode.window.createTextEditorDecorationType({
        textDecoration: 'none; display: none;',
        before: {
          contentText: display,
          color: new vscode.ThemeColor('symbolIcon.operatorForeground'),
          fontStyle: 'normal',
        },
        rangeBehavior: vscode.DecorationRangeBehavior.ClosedClosed,
      });
      this.decorationCache.set(display, dec);
    }
    return dec;
  }

  private clearEditorDecorations(editor: vscode.TextEditor): void {
    const key = editor.document.uri.toString();
    const prevDisplays = this.activeDecorationsByEditor.get(key);
    if (!prevDisplays) {
      return;
    }
    for (const disp of prevDisplays) {
      const dec = this.decorationCache.get(disp);
      if (dec) {
        editor.setDecorations(dec, []);
      }
    }
    this.activeDecorationsByEditor.delete(key);
  }

  private clearAllDecorations(): void {
    for (const editor of vscode.window.visibleTextEditors) {
      this.clearEditorDecorations(editor);
    }
    for (const dec of this.decorationCache.values()) {
      dec.dispose();
    }
    this.decorationCache.clear();
  }

  public updateEditorNow(editor: vscode.TextEditor): void {
    const cfg = readFelixConfig();
    if (!this.enabled || !isFelixDocument(editor.document, cfg)) {
      this.clearEditorDecorations(editor);
      return;
    }

    const vsCfg = vscode.workspace.getConfiguration('felix');
    const revealMode = vsCfg.get<'token' | 'line'>('inlineSymbols.revealMode', 'token');
    const compactSubscripts = vsCfg.get<boolean>('inlineSymbols.compactSimpleSubscripts', true);
    const lexicon = this.lexiconRegistry.getLexiconForFile(editor.document.fileName);

    // Restrict scanning output to the visible viewport (+/- 25 lines) for silky performance.
    let minLine = Number.MAX_SAFE_INTEGER;
    let maxLine = 0;
    for (const vr of editor.visibleRanges) {
      minLine = Math.min(minLine, Math.max(0, vr.start.line - 25));
      maxLine = Math.max(maxLine, vr.end.line + 25);
    }
    if (minLine > maxLine) {
      minLine = 0;
      maxLine = Math.min(editor.document.lineCount - 1, 200);
    }

    const text = editor.document.getText();
    const tokens = scanConcealableTokens(text, {
      lexicon,
      startLine: minLine,
      endLine: maxLine,
      compactSimpleSubscripts: compactSubscripts,
    });

    const selections: CursorSelectionLike[] = editor.selections.map((s) => ({
      startLine: s.start.line,
      startChar: s.start.character,
      endLine: s.end.line,
      endChar: s.end.character,
    }));

    const concealed = filterConcealedTokens(tokens, selections, revealMode);
    this.applyTokenDecorations(editor, concealed);
  }

  private applyTokenDecorations(editor: vscode.TextEditor, tokens: ConcealableToken[]): void {
    const grouped = new Map<string, vscode.Range[]>();
    for (const tok of tokens) {
      const range = new vscode.Range(
        new vscode.Position(tok.line, tok.startChar),
        new vscode.Position(tok.line, tok.endChar),
      );
      const list = grouped.get(tok.display);
      if (list) {
        list.push(range);
      } else {
        grouped.set(tok.display, [range]);
      }
    }

    const editorKey = editor.document.uri.toString();
    const prevDisplays = this.activeDecorationsByEditor.get(editorKey) ?? new Set<string>();
    const nextDisplays = new Set<string>(grouped.keys());

    // Clear displays that are no longer present in this viewport.
    for (const oldDisp of prevDisplays) {
      if (!nextDisplays.has(oldDisp)) {
        const dec = this.decorationCache.get(oldDisp);
        if (dec) {
          editor.setDecorations(dec, []);
        }
      }
    }

    for (const [disp, ranges] of grouped) {
      const dec = this.getOrCreateDecoration(disp);
      editor.setDecorations(dec, ranges);
    }

    this.activeDecorationsByEditor.set(editorKey, nextDisplays);
  }

  public dispose(): void {
    for (const t of this.timers.values()) {
      clearTimeout(t);
    }
    this.timers.clear();
    this.clearAllDecorations();
  }
}
