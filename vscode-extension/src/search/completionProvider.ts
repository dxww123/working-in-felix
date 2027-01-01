import { libraryRelativePath } from '../core/paths';
import * as vscode from 'vscode';
import { readFelixConfig } from '../runtime/binaryResolver';
import { findFelixLibraryRoot, isFelixDocument } from '../runtime/workspaceResolver';
import type { SearchDocument, SearchResultItem } from './models';
import type { FelixSearchManager } from './searchManager';
import type { SearchIndexStore } from './indexStore';
import { toPosixPath } from './parser';
import { buildSnippetStringForDocument } from './editorActions';
import {
  buildCompletionFilterText,
  buildCompletionSortText,
  detectCompletionContext,
  englishCandidates,
  findImportInsertLine,
  CitationCompletions,
  getDefaultCommandCandidates,
  getModuleCompletionCandidates,
} from './completionCore';

interface FelixCompletionMeta {
  item: SearchResultItem;
  libraryRoot: string;
  store: SearchIndexStore;
}

class FelixCompletionItem extends vscode.CompletionItem {
  public felixMeta?: FelixCompletionMeta;
}

function completionKindFor(kind: SearchDocument['kind']): vscode.CompletionItemKind {
  switch (kind) {
    case 'notation':
    case 'lexicon':
      return vscode.CompletionItemKind.Operator;
    case 'phrase':
      return vscode.CompletionItemKind.Snippet;
    case 'structure-item':
      return vscode.CompletionItemKind.Field;
    case 'struct':
    case 'signature':
    case 'inductive':
    case 'datatype':
      return vscode.CompletionItemKind.Struct;
    case 'definition':
    case 'recursive-definition':
    case 'abbreviation':
    case 'construction':
      return vscode.CompletionItemKind.Function;
    case 'theorem':
    case 'claim':
    case 'composition':
    case 'proposition':
    case 'lemma':
    case 'corollary':
    case 'classification':
      return vscode.CompletionItemKind.Reference;
    case 'axiom':
      return vscode.CompletionItemKind.Constant;
    default:
      return vscode.CompletionItemKind.Text;
  }
}

function buildAutoImportEdit(
  document: vscode.TextDocument,
  sourcePath: string,
): vscode.TextEdit | undefined {
  if (!sourcePath || !sourcePath.endsWith('.tex') || sourcePath === 'prelude.tex') {
    return undefined;
  }
  const importLine = `\\import{${toPosixPath(sourcePath)}}`;
  const text = document.getText();
  if (text.includes(importLine)) {
    return undefined;
  }
  const scanCount = Math.min(document.lineCount, 120);
  const lines: string[] = [];
  for (let i = 0; i < scanCount; i++) {
    lines.push(document.lineAt(i).text);
  }
  const { line, needsTrailingBlankLine } = findImportInsertLine(lines);
  const eol = document.eol === vscode.EndOfLine.CRLF ? '\r\n' : '\n';
  const insertText = needsTrailingBlankLine ? `${importLine}${eol}${eol}` : `${importLine}${eol}`;
  return vscode.TextEdit.insert(new vscode.Position(line, 0), insertText);
}

function shortVisibilityLabel(vis: SearchResultItem['visibility']): string {
  if (vis === 'visible') return ' · ✓';
  if (vis === 'same_file') return ' · local';
  if (vis === 'not_imported') return ' · +import';
  return '';
}

export class FelixCompletionProvider implements vscode.CompletionItemProvider {
  private readonly citations = new CitationCompletions();

  public static readonly triggerCharacters = ['\\', '{', ',', '/'];

  constructor(private readonly searchManager: FelixSearchManager) {}

  public provideCompletionItems(
    document: vscode.TextDocument,
    position: vscode.Position,
  ): vscode.CompletionList<FelixCompletionItem> | undefined {
    const enabled = vscode.workspace
      .getConfiguration('felix')
      .get<boolean>('completion.enabled', true);
    if (!enabled) {
      return undefined;
    }

    if (!isFelixDocument(document, readFelixConfig())) {
      return undefined;
    }

    const linePrefix = document.lineAt(position.line).text.slice(0, position.character);
    const ctx = detectCompletionContext(linePrefix);
    if (!ctx) {
      return undefined;
    }

    const { libraryRoot } = findFelixLibraryRoot(document.fileName);
    if (!libraryRoot) {
      return undefined;
    }

    const loaded = this.searchManager.getLoadedIndex(libraryRoot);
    if (!loaded) {
      void this.searchManager.ensureIndexed(libraryRoot);
      return undefined;
    }

    const store = loaded.store;
    const activeRelPath = libraryRelativePath(libraryRoot, document.fileName);
    const replaceRange = new vscode.Range(
      position.line,
      ctx.replaceStartCol,
      position.line,
      position.character,
    );
    const autoImport = vscode.workspace
      .getConfiguration('felix')
      .get<boolean>('completion.autoImport', false);

    // 1. `\import{...}` module path completion
    if (ctx.kind === 'import') {
      const mods = getModuleCompletionCandidates(store, ctx.prefix, activeRelPath, 40);
      const items = mods.map((mod, idx) => {
        const item = new FelixCompletionItem(mod.relativePath, vscode.CompletionItemKind.File);
        item.range = replaceRange;
        item.insertText = mod.relativePath;
        item.sortText = buildCompletionSortText(idx);
        item.detail = `${mod.declarationCount} declaration${mod.declarationCount === 1 ? '' : 's'}`;
        if (mod.declarationPreview.length > 0) {
          const md = new vscode.MarkdownString();
          md.appendMarkdown(`**Module:** \`${mod.relativePath}\`\n\n`);
          md.appendMarkdown(
            `Declarations: ${mod.declarationPreview.map((d) => `\`${d}\``).join(', ')}`,
          );
          item.documentation = md;
        }
        return item;
      });
      return new vscode.CompletionList(items, mods.length >= 40);
    }

    // 2. `\auto{...}` / `\obv{...}` citation label completion
    if (ctx.kind === 'citation') {
      const beforeCursor = document.getText(new vscode.Range(0, 0, position.line, position.character));
      const candidates = this.citations.candidates(store, loaded.engine, activeRelPath, beforeCursor, ctx);

      const items = candidates.map((resItem, idx) => {
        const doc = resItem.doc;
        const label = doc.label || doc.command;
        const item = new FelixCompletionItem(
          {
            label,
            description: `${doc.sourcePath}${shortVisibilityLabel(resItem.visibility)}`,
          },
          completionKindFor(doc.kind),
        );
        item.range = replaceRange;
        item.insertText = label;
        item.filterText = buildCompletionFilterText(ctx.prefix, doc);
        item.sortText = buildCompletionSortText(idx);
        item.detail = `${doc.kind}${doc.purpose ? ` · ${doc.purpose.slice(0, 80)}` : ''}`;
        if (autoImport && resItem.visibility === 'not_imported') {
          const edit = buildAutoImportEdit(document, doc.sourcePath);
          if (edit) item.additionalTextEdits = [edit];
        }
        item.felixMeta = { item: resItem, libraryRoot, store };
        return item;
      });

      return new vscode.CompletionList(items, true);
    }

    // 3. `\Command` or `\中文` notation/command completion
    const nearby = document.getText(new vscode.Range(Math.max(0, position.line - 40), 0,
      position.line, ctx.replaceStartCol));
    let cmdCandidates = ctx.query && !ctx.isNaturalLanguage
      ? englishCandidates(store, ctx.rawPrefix, nearby, activeRelPath) : [];
    if (!ctx.query) {
      cmdCandidates = getDefaultCommandCandidates(store, activeRelPath, 25);
    } else if (!cmdCandidates.length) {
      const res = loaded.engine.search(ctx.query, {
        kindGroup: 'notation',
        limit: 30,
        currentFile: activeRelPath,
        intendedKind: ctx.isNaturalLanguage ? 'construct' : undefined,
      });
      const raw = res.results.length > 0 ? res.results : res.partialResults;
      const seenCmd = new Set<string>();
      cmdCandidates = [];
      for (const r of raw) {
        if (!r.doc.commandBase.startsWith('\\')) continue;
        const key = r.doc.command.toLowerCase();
        if (seenCmd.has(key)) continue;
        seenCmd.add(key);
        cmdCandidates.push(r);
        if (cmdCandidates.length >= 25) break;
      }
    }

    const items = cmdCandidates.map((resItem, idx) => {
      const doc = resItem.doc;
      const target = resItem.linkedDeclaration ?? doc;
      const srcPath = target.sourcePath || doc.sourcePath;
      const item = new FelixCompletionItem(
        {
          label: doc.command,
          detail: doc.unicodePreview ? `  ${doc.unicodePreview}` : undefined,
          description: `${srcPath}${shortVisibilityLabel(resItem.visibility)}`,
        },
        completionKindFor(doc.kind),
      );
      item.range = replaceRange;
      item.insertText = new vscode.SnippetString(buildSnippetStringForDocument(doc));
      if (doc.argNames.length) {
        item.command = { command: 'felix.ai.trackSnippet', title: '', arguments: [document.uri, doc.commandBase] };
      }
      item.filterText = buildCompletionFilterText(ctx.rawPrefix, doc);
      item.sortText = buildCompletionSortText(idx);
      item.detail = `${doc.kind}${doc.purpose ? ` · ${doc.purpose.slice(0, 80)}` : ''}`;
      if (autoImport && resItem.visibility === 'not_imported') {
        const edit = buildAutoImportEdit(document, srcPath);
        if (edit) item.additionalTextEdits = [edit];
      }
      item.felixMeta = { item: resItem, libraryRoot, store };
      return item;
    });

    return new vscode.CompletionList(items, true);
  }

  public resolveCompletionItem(item: FelixCompletionItem): FelixCompletionItem {
    const meta = item.felixMeta;
    if (!meta) return item;

    const { doc, linkedDeclaration, visibility, usageCount } = meta.item;
    const target = linkedDeclaration ?? doc;
    const srcPath = target.sourcePath || doc.sourcePath;
    const lineStart = target.lineStart || doc.lineStart;

    const md = new vscode.MarkdownString();
    const preview = doc.unicodePreview ? ` **${doc.unicodePreview}**` : '';
    const visText =
      visibility === 'visible'
        ? '`✓ Imported`'
        : visibility === 'same_file'
          ? '`Current file`'
          : visibility === 'not_imported' && srcPath.endsWith('.tex')
            ? `\`Needs \\import{${srcPath}}\``
            : '';

    md.appendMarkdown(`\`${doc.command}\`${preview} — *${doc.kind}* ${visText}\n\n`);
    if (doc.purpose) {
      md.appendMarkdown(`${doc.purpose}\n\n`);
    }
    if (srcPath) {
      const loc = lineStart > 0 ? `${srcPath}:${lineStart}` : srcPath;
      const usageSuffix = usageCount > 0 ? ` · ${usageCount} usages` : '';
      md.appendMarkdown(`**Source:** \`${loc}\`${usageSuffix}\n\n`);
    }

    const statement = (target.signature || doc.signature || '').trim();
    if (statement && statement !== doc.command) {
      const truncated = statement.length > 1200 ? `${statement.slice(0, 1200)}\n…` : statement;
      md.appendCodeblock(truncated, 'latex');
    }

    const usages = meta.store.findUsages(doc, 2);
    if (usages.length > 0) {
      md.appendMarkdown('\n**Examples:**\n');
      for (const u of usages) {
        md.appendMarkdown(`- \`${u.sourcePath}:${u.line}\`: \`${u.excerpt.slice(0, 120)}\`\n`);
      }
    }

    item.documentation = md;
    return item;
  }
}
