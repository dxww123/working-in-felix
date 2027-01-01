import { spawn } from 'node:child_process';
import type * as vscode from 'vscode';
import {
  readFelixConfig,
  resolveFelixBinary,
} from '../runtime/binaryResolver';
import { buildFelixProcessEnv } from '../runtime/processEnv';
import { resolveFelixWorkspace } from '../runtime/workspaceResolver';
import { sha256File } from '../runtime/storeCacheManager';
import { fileKey } from './snapshots';
import { trialResponse, type Proposal } from './trial';
import {
  LineSplitter,
  parseInternalSolverSummary,
  parseJsonlRecord,
  parseModuleProgress,
  isModuleTimeline,
  verificationArgs,
  verificationResponse,
  type FelixCompleteRecord,
  type FelixDiagnosticRecord,
  type FelixJsonlRecord,
  type InternalSolverSummary,
  type ModuleProgressEvent,
  type VerificationMode,
} from './protocol';

export interface VerificationResult {
  entryPath: string;
  runId: string;
  complete: FelixCompleteRecord;
  diagnostics: FelixDiagnosticRecord[];
  internalSolver?: InternalSolverSummary;
  stderrLines: string[];
  felixSource: string;
  cancelled?: boolean;
}

interface VerifyOptions {
  mode?: VerificationMode;
  token?: vscode.CancellationToken;
  onProgress?: (event: ModuleProgressEvent) => void;
}

interface ProcessResult {
  records: FelixJsonlRecord[];
  code: number | null;
  stderrLines: string[];
  internalSolver?: InternalSolverSummary;
  felixSource: string;
}

export class VerificationRunner implements vscode.Disposable {
  // Only live children are tracked. Verification of the same entry supersedes
  // its previous run. Trials have their own lifetimes and never use the store.
  private readonly active = new Map<string | symbol, () => void>();

  constructor(
    private readonly context: vscode.ExtensionContext,
    private readonly output: vscode.OutputChannel,
  ) {}

  runtimeIdentity(): string {
    const config = readFelixConfig();
    const felix = resolveFelixBinary(this.context, config);
    const content = felix && sha256File(felix.executable);
    if (!felix || !content) throw new Error('Felix executable unavailable.');
    const policy = Object.entries(buildFelixProcessEnv(config))
      .filter(([key]) => key.startsWith('FELIX_')).sort();
    return JSON.stringify([fileKey(felix.executable), content, config, policy]);
  }

  cancelVerification(entry: string): void {
    this.active.get(entry)?.();
  }

  cancelAll(): void {
    for (const cancel of this.active.values()) cancel();
  }

  dispose(): void {
    this.cancelAll();
  }

  async verifyFile(entryPath: string, options: VerifyOptions = {}): Promise<VerificationResult> {
    const mode = options.mode ?? 'normal';
    const { records, code, ...details } = await this.run(entryPath, options);
    const { complete, diagnostics } = verificationResponse(records, code, mode);
    return { entryPath, runId: complete.run_id, complete, diagnostics, ...details };
  }

  async runTrial(proposal: Proposal, token?: vscode.CancellationToken): Promise<FelixCompleteRecord> {
    const { records, code } = await this.run(proposal.entry, { token }, proposal);
    return trialResponse(records, code, proposal);
  }

  private async run(
    entryPath: string,
    options: VerifyOptions,
    trial?: Proposal,
  ): Promise<ProcessResult> {
    if (options.token?.isCancellationRequested) throw new Error('Verification cancelled.');
    const config = readFelixConfig();
    const felix = resolveFelixBinary(this.context, config);
    if (!felix) throw new Error('Cannot find Felix. Set felix.executablePath to a verifier executable.');
    const ws = resolveFelixWorkspace(entryPath, this.context, config);
    const args = verificationArgs(entryPath, ws.storeDir, config.moduleJobs, options.mode, trial?.suggestion);
    const key = trial ? Symbol('trial') : fileKey(entryPath);
    this.active.get(key)?.();
    this.output.appendLine(`\n=== [felix] ${felix.executable} ${args.join(' ')} ===`);

    return new Promise<ProcessResult>((resolve, reject) => {
      const proc = spawn(felix.executable, args, {
        cwd: ws.workspaceRoot,
        env: buildFelixProcessEnv(config),
        stdio: ['ignore', 'pipe', 'pipe'],
        windowsHide: true,
      });
      const stdout = new LineSplitter();
      const stderr = new LineSplitter();
      const records: FelixJsonlRecord[] = [];
      const stderrLines: string[] = [];
      let internalSolver: InternalSolverSummary | undefined;
      let malformed = false;
      let cancelled = false;
      const cancel = () => {
        if (cancelled) return;
        cancelled = true;
        proc.kill();
      };
      this.active.set(key, cancel);
      const sub = options.token?.onCancellationRequested(cancel);
      const cleanup = () => {
        sub?.dispose();
        if (this.active.get(key) === cancel) this.active.delete(key);
      };
      const readOut = (line: string) => {
        if (cancelled || !line.trim()) return;
        const record = parseJsonlRecord(line);
        if (record) records.push(record);
        else malformed = true;
      };
      const readErr = (line: string) => {
        if (cancelled || !line) return;
        if (!config.showModuleTimeline && isModuleTimeline(line)) return;
        this.output.appendLine(line);
        if (stderrLines.length < 400) stderrLines.push(line);
        const progress = parseModuleProgress(line);
        if (progress) options.onProgress?.(progress);
        internalSolver = parseInternalSolverSummary(line) ?? internalSolver;
      };
      proc.stdout.on('data', (chunk: Buffer) => stdout.push(chunk).forEach(readOut));
      proc.stderr.on('data', (chunk: Buffer) => stderr.push(chunk).forEach(readErr));
      proc.once('error', err => {
        cleanup();
        reject(new Error(cancelled ? 'Verification cancelled.' : `Failed to run Felix: ${err.message}`));
      });
      proc.once('close', code => {
        cleanup();
        stdout.flush().forEach(readOut);
        stderr.flush().forEach(readErr);
        if (cancelled) return reject(new Error('Verification cancelled.'));
        if (malformed || !records.length) {
          const detail = stderrLines.find(line => !line.startsWith('[FELIX_PROFILE]'));
          return reject(new Error(`Felix exited with code ${code} without valid JSONL. ${detail ?? 'See Felix Output.'}`));
        }
        resolve({ records, code, stderrLines, internalSolver, felixSource: felix.source });
      });
    });
  }
}
