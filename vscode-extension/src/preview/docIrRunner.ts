import fs from 'node:fs';
import path from 'node:path';
import { runPreviewProcess } from './previewProcess';
import * as vscode from 'vscode';
import {
  readFelixConfig,
  resolveFelixBinary,
} from '../runtime/binaryResolver';
import { buildFelixProcessEnv } from '../runtime/processEnv';
import { resolveFelixWorkspace } from '../runtime/workspaceResolver';
import { RenderLexicon } from '../lexicon/lexiconLoader';
import type { DocIrModule } from './mathmlRenderer';

interface DocIrManifest {
  schema: string;
  verified: boolean;
  entry_module: string;
  lexicon_file?: string | null;
  modules: Array<{
    id: string;
    path: string;
    file: string;
    title: string;
  }>;
}

export interface DocIrSnapshot {
  module: DocIrModule;
  lexicon: RenderLexicon;
  elapsedMs: number;
  mode: 'entry-only' | 'full-fallback';
}

function loadWorkspaceLexicon(
  lexiconPath: string | undefined,
  fallbackLexicon?: RenderLexicon,
): RenderLexicon {
  if (fallbackLexicon && fallbackLexicon.size > 0) {
    return fallbackLexicon;
  }
  if (lexiconPath && fs.existsSync(lexiconPath)) {
    return RenderLexicon.loadFile(lexiconPath);
  }
  return new RenderLexicon();
}

/**
 * `felix preview <file>` streams the entry module as JSON over stdout
 * without temporary files or parsing proofs in imported modules.
 *
 * Automatically falls back to legacy `--parseonly --emit-doc-ir <dir>` if the user
 * configured an older `felix.exe` without the `preview` subcommand.
 */
export async function generateDocIrSnapshot(
  entryPath: string,
  context: vscode.ExtensionContext,
  output: vscode.OutputChannel,
  signal: AbortSignal,
  fallbackLexicon: () => RenderLexicon | undefined,
): Promise<DocIrSnapshot> {
  const config = readFelixConfig();
  const felix = resolveFelixBinary(context, config);
  if (!felix) {
    throw new Error('Could not locate felix executable for MathML preview.');
  }
  const ws = resolveFelixWorkspace(entryPath, context, config);
  const t0 = Date.now();

  const entryAttempt = await runPreviewProcess(
    felix.executable, ['preview', entryPath], ws.workspaceRoot, buildFelixProcessEnv(config), signal,
  );
  signal.throwIfAborted();

  if (entryAttempt.code === 0 && entryAttempt.stdout.trim().startsWith('{')) {
    const mod = JSON.parse(entryAttempt.stdout) as DocIrModule;
    // Even an empty source template list supersedes the legacy catalog.
    const lexicon = Array.isArray(mod.render_templates)
      ? new RenderLexicon() : loadWorkspaceLexicon(ws.lexiconPath, fallbackLexicon());
    const elapsedMs = Date.now() - t0;
    output.appendLine(
      `[preview] Exported preview doc-ir for ${mod.id} (${mod.items.length} items) in ${elapsedMs}ms`,
    );
    return { module: mod, lexicon, elapsedMs, mode: 'entry-only' };
  }

  // Only fall back to legacy full-graph `--emit-doc-ir` if an older custom `felix.exe` lacks `felix preview`.
  if (!entryAttempt.stderr.includes('unexpected extra positional argument')) {
    const brief = entryAttempt.stderr.trim().split(/\r?\n/).slice(0, 6).join('\n');
    throw new Error(
      brief || `felix preview exited with code ${entryAttempt.code}`,
    );
  }

  output.appendLine(
    '[preview] Custom felix binary lacks `felix preview`; falling back to full --emit-doc-ir...',
  );
  return generateLegacyFullDocIr(entryPath, felix.executable, ws, output, fallbackLexicon, t0, config, signal);
}

async function generateLegacyFullDocIr(
  entryPath: string,
  felixExecutable: string,
  ws: ReturnType<typeof resolveFelixWorkspace>,
  output: vscode.OutputChannel,
  fallbackLexicon: () => RenderLexicon | undefined,
  t0: number,
  config: ReturnType<typeof readFelixConfig>,
  signal: AbortSignal,
): Promise<DocIrSnapshot> {
  fs.mkdirSync(ws.previewDir, { recursive: true });
  const parentTmp = fs.mkdtempSync(path.join(ws.previewDir, 'run-'));
  const outDir = path.join(parentTmp, 'export');

  try {
    const result = await runPreviewProcess(
      felixExecutable, [entryPath, '--parseonly', '--emit-doc-ir', outDir],
      ws.workspaceRoot, buildFelixProcessEnv(config), signal, false,
    );
    signal.throwIfAborted();
    if (result.code !== 0) {
      const brief = result.stderr.trim().split(/\r?\n/).slice(0, 6).join('\n');
      throw new Error(brief || `felix --parseonly exited with code ${result.code}`);
    }

    const manifest = JSON.parse(
      fs.readFileSync(path.join(outDir, 'manifest.json'), 'utf8'),
    ) as DocIrManifest;
    const entryMeta =
      manifest.modules.find((m) => m.id === manifest.entry_module) ??
      manifest.modules[manifest.modules.length - 1];
    if (!entryMeta) {
      throw new Error('Exported felix-doc-ir manifest contained no modules.');
    }
    const mod = JSON.parse(fs.readFileSync(path.join(outDir, entryMeta.file), 'utf8')) as DocIrModule;
    if (mod.schema !== manifest.schema) {
      throw new Error('Felix preview module and manifest use different schemas.');
    }

    let lexicon = Array.isArray(mod.render_templates)
      ? new RenderLexicon() : loadWorkspaceLexicon(ws.lexiconPath, fallbackLexicon());
    if (!Array.isArray(mod.render_templates) && manifest.lexicon_file) {
      const exportedLex = path.join(outDir, manifest.lexicon_file);
      if (fs.existsSync(exportedLex)) {
        lexicon = RenderLexicon.loadFile(exportedLex);
      }
    }

    const elapsedMs = Date.now() - t0;
    output.appendLine(
      `[preview] Exported legacy full doc-ir for ${mod.id} (${mod.items.length} items) in ${elapsedMs}ms`,
    );
    return { module: mod, lexicon, elapsedMs, mode: 'full-fallback' };
  } finally {
    try {
      fs.rmSync(parentTmp, { recursive: true, force: true });
    } catch {
      // Ignore transient Windows cleanup lock.
    }
  }
}
