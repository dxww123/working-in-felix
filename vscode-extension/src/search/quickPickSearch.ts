import * as vscode from 'vscode';
import { PROOF_KINDS, type SearchCommandKind, type SearchResultItem } from './models';
import type { FelixSearchManager } from './searchManager';
import {
  ensureImportInEditor,
  insertCommandIntoActiveEditor,
  revealSearchLocation,
} from './editorActions';

interface SearchQuickPickItem extends vscode.QuickPickItem {
  result?: SearchResultItem;
  action?: 'open-sidebar';
}

const BTN_GO_TO_DEF: vscode.QuickInputButton = {
  iconPath: new vscode.ThemeIcon('go-to-file'),
  tooltip: 'Go to Definition',
};

const BTN_ADD_IMPORT: vscode.QuickInputButton = {
  iconPath: new vscode.ThemeIcon('add'),
  tooltip: 'Insert \\import{...} into active file',
};

const BTN_OPEN_SIDEBAR: vscode.QuickInputButton = {
  iconPath: new vscode.ThemeIcon('open-preview'),
  tooltip: 'Open in Felix Command Search sidebar (full statement & usages)',
};

function iconForKind(kind: SearchCommandKind): string {
  if (PROOF_KINDS.has(kind)) return '$(symbol-event)';
  switch (kind) {
    case 'notation':
    case 'lexicon':
      return '$(symbol-operator)';
    case 'phrase':
      return '$(symbol-string)';
    case 'structure-item':
      return '$(symbol-field)';
    case 'struct':
    case 'signature':
    case 'inductive':
    case 'datatype':
      return '$(symbol-struct)';
    case 'definition':
    case 'recursive-definition':
    case 'abbreviation':
    case 'construction':
      return '$(symbol-method)';
    default:
      return '$(symbol-misc)';
  }
}

function visibilityTag(vis: SearchResultItem['visibility']): string {
  if (vis === 'visible') return '$(check) imported';
  if (vis === 'same_file') return '$(file-code) current file';
  if (vis === 'not_imported') return '$(add) needs \\import';
  return '';
}

function buildQuickPickItem(item: SearchResultItem): SearchQuickPickItem {
  const { doc, linkedDeclaration, visibility } = item;
  const icon = iconForKind(doc.kind);
  const sym = doc.unicodePreview ? `${doc.unicodePreview}  ` : '';
  const srcPath = linkedDeclaration?.sourcePath || doc.sourcePath;
  const srcLine = linkedDeclaration?.lineStart || doc.lineStart;
  const loc = srcPath ? (srcLine > 0 ? `${srcPath}:${srcLine}` : srcPath) : '';
  const vis = visibilityTag(visibility);
  const descParts = [doc.kind, loc, vis].filter(Boolean);

  const buttons: vscode.QuickInputButton[] = [];
  if (srcPath) {
    buttons.push(BTN_GO_TO_DEF);
  }
  if (visibility === 'not_imported' && srcPath.endsWith('.tex')) {
    buttons.push(BTN_ADD_IMPORT);
  }
  buttons.push(BTN_OPEN_SIDEBAR);

  return {
    label: `${icon} ${sym}${doc.command}`,
    description: descParts.join('  ·  '),
    detail: doc.purpose || undefined,
    alwaysShow: true,
    buttons,
    result: item,
  };
}

/**
 * Open the keyboard-first Quick Pick natural-language search (`Ctrl+Alt+F`).
 */
export async function openQuickPickCommandSearch(
  searchManager: FelixSearchManager,
  openInSidebar: (query: string) => Promise<void>,
  initialQuery = '',
): Promise<void> {
  const { libraryRoot } = searchManager.resolveActiveLibraryRoot();
  if (!libraryRoot) {
    vscode.window.showWarningMessage(
      'Felix: Open a Felix library workspace (containing lexicon.tsv or prelude.tex) to search commands.',
    );
    return;
  }

  const qp = vscode.window.createQuickPick<SearchQuickPickItem>();
  qp.title = 'Felix: Search Library Commands';
  qp.placeholder =
    '搜索命令或定理（支持中英文，如：构造博雷尔σ代数、op:、def:、thm:、@measure、imported:）';
  qp.matchOnDescription = false;
  qp.matchOnDetail = false;
  qp.value = initialQuery;

  let debounceTimer: NodeJS.Timeout | undefined;
  let disposed = false;

  const refreshItems = () => {
    if (disposed) return;
    const stats = searchManager.getStatsForActiveLibrary();
    qp.busy = !stats || stats.phase === 'partial';

    const raw = qp.value.trim();
    if (!raw) {
      const statusText = stats
        ? stats.phase === 'ready'
          ? `${stats.totalDocuments.toLocaleString()} indexed commands across ${stats.indexedTexFiles.toLocaleString()} .tex files`
          : `Indexing library… (${stats.totalDocuments.toLocaleString()} notations/lexicon ready)`
        : 'Starting search index…';
      qp.items = [
        {
          label: '$(search) Type Chinese or English keywords, or a \\command name',
          description: statusText,
          detail:
            'Filters: op: (notation) · def: (definitions) · thm: (theorems) · @measure (namespace) · imported:',
          alwaysShow: true,
          action: 'open-sidebar',
        },
      ];
      return;
    }

    const { response } = searchManager.search(raw, { limit: 20 });
    if (!response) {
      qp.items = [];
      return;
    }

    const items: SearchQuickPickItem[] = [];
    if (response.confidence === 'high' && response.results.length > 0) {
      for (const r of response.results) {
        items.push(buildQuickPickItem(r));
      }
    } else if (response.confidence === 'low' && response.partialResults.length > 0) {
      items.push({
        label: `$(warning) Low confidence — missing: ${response.missingCoreTerms.join(', ')}`,
        description: 'Partial matches below',
        kind: vscode.QuickPickItemKind.Separator,
      });
      for (const r of response.partialResults) {
        items.push(buildQuickPickItem(r));
      }
    } else {
      items.push({
        label: '$(info) No matching commands found',
        description: `${response.timingMs}ms`,
        detail: 'Try broader English/Chinese terms or open the Command Search sidebar.',
        alwaysShow: true,
        action: 'open-sidebar',
      });
    }

    qp.items = items;
  };

  const indexSub = searchManager.onDidUpdateIndex(() => {
    refreshItems();
  });

  qp.onDidChangeValue(() => {
    if (debounceTimer) clearTimeout(debounceTimer);
    debounceTimer = setTimeout(refreshItems, 35);
  });

  qp.onDidTriggerItemButton(async (ev) => {
    const res = ev.item.result;
    if (!res) return;
    const targetDoc = res.linkedDeclaration ?? res.doc;

    if (ev.button === BTN_GO_TO_DEF) {
      qp.hide();
      const targetPath = targetDoc.sourcePath || res.doc.sourcePath;
      const targetLine = targetDoc.lineStart || res.doc.lineStart;
      if (targetPath) {
        await revealSearchLocation(libraryRoot, targetPath, targetLine, 1);
      }
    } else if (ev.button === BTN_ADD_IMPORT) {
      const targetPath = targetDoc.sourcePath || res.doc.sourcePath;
      if (targetPath) {
        await ensureImportInEditor(
          vscode.window.activeTextEditor,
          targetPath,
          libraryRoot,
          searchManager.getStoreForActiveLibrary(),
        );
        refreshItems();
      }
    } else if (ev.button === BTN_OPEN_SIDEBAR) {
      const query = qp.value.trim() || res.doc.commandBase;
      qp.hide();
      await openInSidebar(query);
    }
  });

  qp.onDidAccept(async () => {
    const selected = qp.selectedItems[0];
    if (!selected) return;
    if (selected.action === 'open-sidebar') {
      const query = qp.value.trim();
      qp.hide();
      await openInSidebar(query);
      return;
    }
    const res = selected.result;
    if (!res) return;
    qp.hide();
    await insertCommandIntoActiveEditor(res.doc, {
      store: searchManager.getStoreForActiveLibrary(),
      libraryRoot,
    });
  });

  qp.onDidHide(() => {
    disposed = true;
    if (debounceTimer) clearTimeout(debounceTimer);
    indexSub.dispose();
    qp.dispose();
  });

  qp.show();
  void searchManager.ensureIndexed(libraryRoot).then(() => refreshItems());
  refreshItems();
}
