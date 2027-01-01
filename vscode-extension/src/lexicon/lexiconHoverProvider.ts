import * as vscode from 'vscode';
import { readFelixConfig } from '../runtime/binaryResolver';
import { isFelixDocument } from '../runtime/workspaceResolver';
import type { FelixLexiconRegistry } from './inlineConcealProvider';
import { BUILTIN_TEX_SYMBOLS, compileLexiconInlineSymbol } from './mathmlToUnicode';

export class FelixLexiconHoverProvider implements vscode.HoverProvider {
  constructor(private readonly lexiconRegistry: FelixLexiconRegistry) {}

  provideHover(
    document: vscode.TextDocument,
    position: vscode.Position,
  ): vscode.Hover | undefined {
    const cfg = readFelixConfig();
    if (!isFelixDocument(document, cfg)) {
      return undefined;
    }
    const wordRange = document.getWordRangeAtPosition(position, /\\[A-Za-z][A-Za-z0-9_]*/);
    if (!wordRange) {
      return undefined;
    }
    const rawCmd = document.getText(wordRange);
    const marker = rawCmd.slice(1);
    const lexicon = this.lexiconRegistry.getLexiconForFile(document.fileName);
    const entries = lexicon?.lookupByMarker(marker) ?? [];
    const builtin = BUILTIN_TEX_SYMBOLS[marker];

    if (entries.length === 0 && !builtin) {
      return undefined;
    }

    const md = new vscode.MarkdownString();
    md.isTrusted = true;

    if (entries.length > 0) {
      const primary = entries[0];
      const compiled = compileLexiconInlineSymbol(primary);
      const preview = compiled?.headDisplay ?? builtin ?? marker;
      md.appendMarkdown(`### \`${rawCmd}\` → **${preview}**\n\n`);
      for (const e of entries.slice(0, 4)) {
        md.appendMarkdown(
          `- **${e.category}** (arity ${e.arity}): \`${e.template}\`\n`,
        );
      }
      if (lexicon?.sourcePath) {
        const uri = vscode.Uri.file(lexicon.sourcePath).with({
          fragment: `L${primary.lineNumber}`,
        });
        md.appendMarkdown(
          `\n[Edit in \`lexicon.tsv\` (line ${primary.lineNumber})](${uri.toString()})`,
        );
      }
    } else if (builtin) {
      md.appendMarkdown(`### \`${rawCmd}\` → **${builtin}**\n\nBuilt-in Felix/LaTeX math symbol.`);
    }

    return new vscode.Hover(md, wordRange);
  }
}
