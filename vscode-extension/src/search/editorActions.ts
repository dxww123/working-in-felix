import path from 'node:path';
import { libraryRelativePath } from '../core/paths';
import * as vscode from 'vscode';
import type { SearchDocument } from './models';
import type { SearchIndexStore } from './indexStore';
import { toPosixPath } from './parser';

function escapeSnippetPlaceholder(text: string): string {
  return text.replace(/[$}\\]/g, '\\$&');
}

function escapeSnippetLiteral(text: string): string {
  return text.replace(/[$}\\]/g, '\\$&');
}

/**
 * Build a VS Code Snippet string with tab stops for a search document.
 * Examples:
 * - `\BorelSigmaAlgebra{X}` -> `\\BorelSigmaAlgebra{${1:X}}`
 * - `\realCoordinatePartial{I}{f}{i}` -> `\\realCoordinatePartial{${1:I}}{${2:f}}{${3:i}}`
 * - `\carrier[S]` (structop) -> `\\carrier[${1:S}]`
 * - Theorem/lemma label inside `\auto{...}` -> `label`, otherwise `label` (or `\auto{label}` when requested)
 */
export function buildSnippetStringForDocument(
  doc: SearchDocument,
  options?: { asCitation?: boolean; insideCitation?: boolean },
): string {
  if (doc.commandBase.startsWith('\\')) {
    const literalBase = escapeSnippetLiteral(doc.commandBase);
    if (doc.argNames.length === 0) {
      return literalBase;
    }
    const shapes = doc.command.slice(doc.command.indexOf(doc.commandBase) + doc.commandBase.length)
      .match(/\{[^{}]*\}|\[[^\[\]]*\]/g);
    const args = doc.argNames
      .map((name, idx) => {
        const square = shapes?.length === doc.argNames.length ? shapes[idx][0] === '[' : doc.bracketArgs;
        const stop = '${' + (idx + 1) + ':' + escapeSnippetPlaceholder(name) + '}';
        return square ? '[' + stop + ']' : '{' + stop + '}';
      })
      .join('');
    return `${literalBase}${args}`;
  }

  if (doc.kind === 'phrase') {
    return escapeSnippetLiteral(doc.command);
  }

  // Theorem / definition / lemma label
  const label = doc.label || doc.command;
  if (options?.asCitation && !options.insideCitation) {
    return `\\\\auto{${escapeSnippetLiteral(label)}}`;
  }
  return escapeSnippetLiteral(label);
}

/**
 * Detect whether the cursor in `editor` is currently inside `\auto{...}` or `\obv{...}`.
 */
export function isCursorInsideCitation(editor: vscode.TextEditor): boolean {
  const pos = editor.selection.active;
  const line = editor.document.lineAt(pos.line).text;
  const before = line.slice(0, pos.character);
  const lastCmd = Math.max(before.lastIndexOf('\\auto{'), before.lastIndexOf('\\obv{'));
  if (lastCmd < 0) return false;
  const closeAfter = before.indexOf('}', lastCmd);
  return closeAfter < 0;
}

/**
 * Insert the command/label snippet into the active `.tex` editor, or copy to clipboard
 * when no `.tex` editor is active.
 */
export async function insertCommandIntoActiveEditor(
  doc: SearchDocument,
  options?: {
    store?: SearchIndexStore;
    libraryRoot?: string;
    autoImport?: boolean;
    asCitation?: boolean;
  },
): Promise<boolean> {
  let editor = vscode.window.activeTextEditor;
  if (!editor || !editor.document.fileName.toLowerCase().endsWith('.tex')) {
    editor = vscode.window.visibleTextEditors.find((e) =>
      e.document.fileName.toLowerCase().endsWith('.tex'),
    );
  }

  if (!editor) {
    await vscode.env.clipboard.writeText(doc.command);
    vscode.window.showInformationMessage(
      `Felix: No active .tex editor. Copied '${doc.command}' to clipboard.`,
    );
    return false;
  }

  const insideCitation = isCursorInsideCitation(editor);
  const snippetStr = buildSnippetStringForDocument(doc, {
    asCitation: options?.asCitation,
    insideCitation,
  });

  await vscode.window.showTextDocument(editor.document, editor.viewColumn, false);
  await editor.insertSnippet(new vscode.SnippetString(snippetStr));
  if (doc.argNames.length) {
    await vscode.commands.executeCommand('felix.ai.trackSnippet', editor.document.uri, doc.commandBase);
  }

  const autoImportSetting = vscode.workspace
    .getConfiguration('felix')
    .get<boolean>('search.autoImportOnInsert', false);

  if (
    (options?.autoImport || autoImportSetting) &&
    doc.sourcePath &&
    doc.sourcePath.endsWith('.tex') &&
    options?.libraryRoot
  ) {
    await ensureImportInEditor(editor, doc.sourcePath, options.libraryRoot, options.store);
  }

  return true;
}

/**
 * Ensure `\import{<moduleRelativePath>}` is present in `editor` unless already
 * directly or transitively imported (or identical to the current file).
 */
export async function ensureImportInEditor(
  editor: vscode.TextEditor | undefined,
  moduleRelativePath: string,
  libraryRoot: string,
  store?: SearchIndexStore,
): Promise<'inserted' | 'already_imported' | 'same_file' | 'no_editor'> {
  let targetEditor = editor;
  if (!targetEditor || !targetEditor.document.fileName.toLowerCase().endsWith('.tex')) {
    targetEditor = vscode.window.visibleTextEditors.find((e) =>
      e.document.fileName.toLowerCase().endsWith('.tex'),
    );
  }
  if (!targetEditor) {
    vscode.window.showWarningMessage('Felix: Open a .tex file to insert \\import{...}.');
    return 'no_editor';
  }

  const targetRel = toPosixPath(moduleRelativePath);
  if (!targetRel.endsWith('.tex') || targetRel === 'prelude.tex') {
    return 'already_imported';
  }

  const currentRel = libraryRelativePath(libraryRoot, targetEditor.document.fileName);
  if (!currentRel) {
    vscode.window.showWarningMessage('Felix: Open a file in this library to insert the import.');
    return 'no_editor';
  }
  if (currentRel === targetRel) {
    vscode.window.setStatusBarMessage(`Felix: '${targetRel}' is the current file.`, 2500);
    return 'same_file';
  }

  const text = targetEditor.document.getText();
  const importLineText = `\\import{${targetRel}}`;
  if (text.includes(importLineText)) {
    vscode.window.setStatusBarMessage(`Felix: ${importLineText} is already imported.`, 2500);
    return 'already_imported';
  }

  if (store) {
    const closure = store.getImportClosure(currentRel);
    if (closure.has(targetRel)) {
      vscode.window.setStatusBarMessage(
        `Felix: '${targetRel}' is already transitively imported.`,
        2500,
      );
      return 'already_imported';
    }
  }

  // Find the last `\import{...}` line near the top of the document
  let lastImportLine = -1;
  const lineCount = Math.min(targetEditor.document.lineCount, 120);
  for (let i = 0; i < lineCount; i++) {
    const lineText = targetEditor.document.lineAt(i).text.trim();
    if (/^\\import\{[^}]+\}/.test(lineText)) {
      lastImportLine = i;
    }
  }

  const eol = targetEditor.document.eol === vscode.EndOfLine.CRLF ? '\r\n' : '\n';
  const edit = new vscode.WorkspaceEdit();
  if (lastImportLine >= 0) {
    const insertPos = new vscode.Position(lastImportLine + 1, 0);
    edit.insert(targetEditor.document.uri, insertPos, `${importLineText}${eol}`);
  } else {
    edit.insert(targetEditor.document.uri, new vscode.Position(0, 0), `${importLineText}${eol}${eol}`);
  }

  const applied = await vscode.workspace.applyEdit(edit);
  if (applied) {
    vscode.window.setStatusBarMessage(`Felix: Added ${importLineText}`, 3000);
    return 'inserted';
  }
  return 'no_editor';
}

export async function revealSearchLocation(
  libraryRoot: string,
  relativePath: string,
  line = 1,
  col = 1,
): Promise<void> {
  const absPath = path.isAbsolute(relativePath)
    ? relativePath
    : path.join(libraryRoot, relativePath);
  const uri = vscode.Uri.file(path.resolve(absPath));
  const doc = await vscode.workspace.openTextDocument(uri);
  const editor = await vscode.window.showTextDocument(doc);
  const pos = new vscode.Position(Math.max(0, line - 1), Math.max(0, col - 1));
  editor.selection = new vscode.Selection(pos, pos);
  editor.revealRange(new vscode.Range(pos, pos), vscode.TextEditorRevealType.InCenter);
}
