import fs from 'node:fs';
import path from 'node:path';
import * as vscode from 'vscode';
import { sha256File } from './storeCacheManager';
import {
  PLATFORM_SPECS,
  type VsCodePlatformTarget,
} from './platformTargets';
import { findBundle } from './bundledBinary';

export interface ResolvedFelixBinary {
  executable: string;
  source: string;
  target?: VsCodePlatformTarget;
}

export type StoreStrategy = 'autoDetectWorkspace' | 'workspace' | 'globalStorage';

export interface FelixRuntimeConfig {
  executablePath: string;
  storeStrategy: StoreStrategy;
  storeDirectory: string;
  atpTotalBytes: number;
  moduleJobs: number;
  showModuleTimeline: boolean;
  autoSaveBeforeVerify: boolean;
  verifyOnSave: boolean;
  forceEnableForAllTex: boolean;
}

export function readFelixConfig(): FelixRuntimeConfig {
  const cfg = vscode.workspace.getConfiguration('felix');
  const rawStrategy = cfg.get<string>('storeStrategy', 'workspace');
  const storeStrategy: StoreStrategy =
    rawStrategy === 'autoDetectWorkspace' || rawStrategy === 'globalStorage'
      ? rawStrategy
      : 'workspace';
  return {
    executablePath: cfg.get<string>('executablePath', '').trim(),
    storeStrategy,
    storeDirectory: cfg.get<string>('storeDirectory', '').trim(),
    atpTotalBytes: cfg.get<number>('atpTotalBytes', 0),
    moduleJobs: cfg.get<number>('moduleJobs', 0),
    showModuleTimeline: cfg.get<boolean>('showModuleTimeline', false),
    autoSaveBeforeVerify: cfg.get<boolean>('autoSaveBeforeVerify', true),
    verifyOnSave: cfg.get<boolean>('verifyOnSave', false),
    forceEnableForAllTex: cfg.get<boolean>('forceEnableForAllTex', false),
  };
}

function ensureExecutableBit(filePath: string): void {
  if (process.platform === 'win32') {
    return;
  }
  try {
    const stat = fs.statSync(filePath);
    if ((stat.mode & 0o100) === 0) {
      fs.chmodSync(filePath, (stat.mode & 0o777) | 0o100);
    }
  } catch {
    // Ignore permission errors on read-only installs.
  }
}

/**
 * On Windows, a development folder (or downloaded zip folder) may inherit
 * `Mandatory Label\Low Mandatory Level`, forcing child `.exe` processes into
 * Windows Low Integrity mode where writing to Medium-integrity store/temp dirs
 * fails with `os error 5` (Access Denied). Mirroring bundled `bin/<target>/`
 * into VS Code's `globalStorageUri` (under `%APPDATA%`, guaranteed Medium Integrity)
 * creates clean Medium-integrity executables. File timestamps cannot identify a build.
 */
function ensureCleanWindowsExecutable(
  context: vscode.ExtensionContext,
  target: VsCodePlatformTarget,
  bundledPath: string,
): string {
  if (process.platform !== 'win32') {
    return bundledPath;
  }
  try {
    const srcDir = path.dirname(bundledPath);
    const dstDir = path.join(context.globalStorageUri.fsPath, 'bin', target);
    fs.mkdirSync(dstDir, { recursive: true });
    for (const entry of fs.readdirSync(srcDir, { withFileTypes: true })) {
      if (!entry.isFile()) continue;
      const srcFile = path.join(srcDir, entry.name);
      const dstFile = path.join(dstDir, entry.name);
      const srcStat = fs.statSync(srcFile);
      let needsCopy = true;
      if (fs.existsSync(dstFile)) {
        const dstStat = fs.statSync(dstFile);
        if (
          dstStat.size === srcStat.size &&
          sha256File(srcFile) === sha256File(dstFile)
        ) {
          needsCopy = false;
        }
      }
      if (needsCopy) {
        try {
          fs.copyFileSync(srcFile, dstFile);
          fs.utimesSync(dstFile, srcStat.atime, srcStat.mtime);
        } catch {
          // A running older build may keep its mirror locked.
          return bundledPath;
        }
      }
    }
    const mirrored = path.join(dstDir, path.basename(bundledPath));
    return fs.existsSync(mirrored) ? mirrored : bundledPath;
  } catch {
    return bundledPath;
  }
}

function findInPath(names: string[]): string | undefined {
  const pathEnv = process.env.PATH || '';
  const dirs = pathEnv.split(path.delimiter).filter(Boolean);
  for (const dir of dirs) {
    for (const name of names) {
      const candidate = path.resolve(process.platform === 'win32' ? dir.replace(/^"(.*)"$/, '$1') : dir, name);
      try {
        if (!fs.statSync(candidate).isFile()) continue;
        if (process.platform !== 'win32') fs.accessSync(candidate, fs.constants.X_OK);
        return candidate;
      } catch {
        // Keep looking if this PATH entry is missing or not executable.
      }
    }
  }
  return undefined;
}

export function resolveFelixBinary(
  context: vscode.ExtensionContext,
  config: FelixRuntimeConfig,
): ResolvedFelixBinary | undefined {
  // 1. User configured path
  if (config.executablePath) {
    if (fs.existsSync(config.executablePath)) {
      return { executable: config.executablePath, source: 'setting (felix.executablePath)' };
    }
    return { executable: config.executablePath, source: 'setting (felix.executablePath, unverified)' };
  }

  // 2. Bundled platform-specific binary in bin/<platform>-<arch>/
  const bundle = findBundle(context.extensionPath);
  if (bundle) {
    const {target, executable: bundled} = bundle;
    const exeName = PLATFORM_SPECS[target].felixExe;
    ensureExecutableBit(bundled);
    const runnable = ensureCleanWindowsExecutable(context, target, bundled);
    if (runnable !== bundled && sha256File(runnable) !== bundle.digest) {
      throw new Error('Felix mirror differs from the installed binary.');
    }
    return { executable: runnable, source: `bundled (bin/${target}/${exeName})`, target };
  }

  // 3. Development sibling checkout (`../verifier/target/release/felix[.exe]`)
  const exeName = process.platform === 'win32' ? 'felix.exe' : 'felix';
  const sibling = path.resolve(
    context.extensionPath,
    '..',
    'verifier',
    'target',
    'release',
    exeName,
  );
  if (context.extensionMode === vscode.ExtensionMode.Development && fs.existsSync(sibling)) {
    return { executable: sibling, source: 'sibling checkout (../verifier)' };
  }

  // 4. System PATH
  const pathNames = process.platform === 'win32' ? ['felix.exe', 'felix'] : ['felix'];
  const inPath = findInPath(pathNames);
  if (inPath) {
    return { executable: inPath, source: 'PATH' };
  }

  return undefined;
}
