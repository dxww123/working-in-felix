import crypto from 'node:crypto';
import { pathKey } from '../core/paths';
import fs from 'node:fs';
import path from 'node:path';
import * as vscode from 'vscode';
import type { FelixRuntimeConfig } from './binaryResolver';
import { isValidFelixStoreDir } from './storeCacheManager';
import { isEscaped, readSource } from '../search/declarationScope';

export interface FelixWorkspaceInfo {
  /** Directory containing `lexicon.tsv` or `prelude.tex` (typically `<repo>/library`). */
  libraryRoot?: string;
  /** Path to `lexicon.tsv` if present. */
  lexiconPath?: string;
  /** Repository / workspace folder root. */
  workspaceRoot: string;
  /** Persistent store directory for `felix --store`. */
  storeDir: string;
  /** Human-readable explanation of how `storeDir` was chosen. */
  storeSource: string;
  /** Clean transient staging root for fallback `felix --parseonly --emit-doc-ir`. */
  previewDir: string;
}

const FELIX_TEX_PATTERN =
  /\\(?:import|obv|auto|carrier|reduct|structure)\b|\\begin\s*\{(?:struct|abbreviation|classification|composition|inductive|datatype|signature|construction|instance|subproof|byCase)\*?\}/g;

/**
 * Walk upward from `filePath` to locate a Felix library root (`lexicon.tsv` or `prelude.tex`).
 */
export function findFelixLibraryRoot(filePath: string): {
  libraryRoot?: string;
  lexiconPath?: string;
} {
  let cur = path.dirname(path.resolve(filePath));
  const root = path.parse(cur).root;
  for (let depth = 0; depth < 12; depth++) {
    const lex = path.join(cur, 'lexicon.tsv');
    const prelude = path.join(cur, 'prelude.tex');
    const nestedLex = path.join(cur, 'library', 'lexicon.tsv');
    const nestedPrelude = path.join(cur, 'library', 'prelude.tex');

    if (fs.existsSync(lex) || fs.existsSync(prelude)) {
      return {
        libraryRoot: cur,
        lexiconPath: fs.existsSync(lex) ? lex : undefined,
      };
    }
    if (fs.existsSync(nestedLex) || fs.existsSync(nestedPrelude)) {
      return {
        libraryRoot: path.join(cur, 'library'),
        lexiconPath: fs.existsSync(nestedLex) ? nestedLex : undefined,
      };
    }
    if (cur === root) {
      break;
    }
    const parent = path.dirname(cur);
    if (parent === cur) {
      break;
    }
    cur = parent;
  }
  return {};
}

export function resolveFelixWorkspace(
  filePath: string,
  context: vscode.ExtensionContext,
  config: FelixRuntimeConfig,
): FelixWorkspaceInfo {
  const { libraryRoot, lexiconPath } = findFelixLibraryRoot(filePath);
  const wsFolder = vscode.workspace.getWorkspaceFolder(vscode.Uri.file(filePath));
  const workspaceRoot =
    wsFolder?.uri.fsPath ??
    (libraryRoot ? path.dirname(libraryRoot) : path.dirname(path.resolve(filePath)));

  const wsHash = crypto
    .createHash('sha256')
    .update(pathKey(workspaceRoot))
    .digest('hex')
    .slice(0, 12);
  const storageBase = context.globalStorageUri.fsPath;
  const globalStoreDir = path.join(storageBase, 'stores', wsHash);
  const wsStoreDir = path.join(workspaceRoot, '.cache', 'store');

  let storeDir: string;
  let storeSource: string;
  if (config.storeDirectory) {
    storeDir = path.isAbsolute(config.storeDirectory)
      ? config.storeDirectory
      : path.join(workspaceRoot, config.storeDirectory);
    storeSource = 'custom setting (felix.storeDirectory)';
  } else if (config.storeStrategy === 'workspace') {
    storeDir = wsStoreDir;
    storeSource = 'workspace (.cache/store)';
  } else if (config.storeStrategy === 'globalStorage') {
    storeDir = globalStoreDir;
    storeSource = 'VS Code globalStorage';
  } else if (isValidFelixStoreDir(wsStoreDir)) {
    // The verifier reports actual store I/O failures. Do not create probe files.
    try {
      fs.accessSync(wsStoreDir, fs.constants.W_OK);
      storeDir = wsStoreDir;
      storeSource = 'auto-detected workspace (.cache/store)';
    } catch {
      storeDir = globalStoreDir;
      storeSource = 'globalStorage (workspace cache unavailable)';
    }
  } else {
    storeDir = globalStoreDir;
    storeSource = 'globalStorage (no workspace cache detected)';
  }

  return {
    libraryRoot,
    lexiconPath,
    workspaceRoot,
    storeDir,
    storeSource,
    previewDir: path.join(storageBase, 'preview'),
  };
}

/**
 * Determine whether a `.tex` document belongs to a Felix library or contains Felix
 * formalization constructs (non-intrusive: ordinary LaTeX documents return `false`
 * unless `felix.forceEnableForAllTex` is enabled).
 */
export function isFelixDocument(
  doc: vscode.TextDocument,
  config: FelixRuntimeConfig,
): boolean {
  if (doc.uri.scheme !== 'file') {
    return false;
  }
  if (!doc.fileName.toLowerCase().endsWith('.tex')) {
    return false;
  }
  if (config.forceEnableForAllTex) {
    return true;
  }
  const { libraryRoot } = findFelixLibraryRoot(doc.fileName);
  if (libraryRoot) {
    return true;
  }
  // Inspect first 8 KiB for Felix-specific commands/environments.
  const { text, valid } = readSource(doc.getText().slice(0, 8192));
  for (const match of text.matchAll(FELIX_TEX_PATTERN)) {
    if (!isEscaped(text, match.index!) && valid(match.index!, match.index! + match[0].length)) return true;
  }
  return false;
}
