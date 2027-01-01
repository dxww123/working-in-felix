import * as vscode from 'vscode';
import type { ModuleProgressEvent } from '../verifier/protocol';
import type { VerificationResult } from '../verifier/verificationRunner';
import { cacheFailureText, declarationCacheText, proofStateText, verificationVerdict } from '../verifier/verdict';

export class FelixStatusBar implements vscode.Disposable {
  private readonly item: vscode.StatusBarItem;

  constructor() {
    this.item = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 90);
    this.item.command = 'felix.verifyCurrentFile';
    this.setIdle();
  }

  public show(): void {
    this.item.show();
  }

  public hide(): void {
    this.item.hide();
  }

  public setIdle(symbolsEnabled?: boolean): void {
    const symTag = symbolsEnabled === undefined ? '' : symbolsEnabled ? ' · ∑' : '';
    this.item.text = `$(play) Felix: Ready${symTag}`;
    this.item.backgroundColor = undefined;
    this.item.tooltip = 'Click to verify the active Felix .tex file (Ctrl+Alt+R)';
  }

  public setRunning(progress?: ModuleProgressEvent): void {
    if (progress) {
      this.item.text = `$(sync~spin) Felix: Checking (${progress.current}/${progress.total})`;
      this.item.tooltip = `Verifying ${progress.modulePath}...`;
    } else {
      this.item.text = '$(sync~spin) Felix: Checking...';
      this.item.tooltip = 'Felix verification in progress...';
    }
    this.item.backgroundColor = undefined;
  }

  public setResult(result: VerificationResult): void {
    const verdict = verificationVerdict(result);
    if (verdict === 'invalid') return this.setError(proofStateText(verdict));
    const c = result.complete;
    const sec = (c.timing.wall_ms / 1000).toFixed(2);
    const declarations = declarationCacheText(c);
    const detail = declarations ? `\nCurrent file · ${declarations.detail}` : '';
    const cacheFailure = cacheFailureText(c);
    if (cacheFailure) {
      this.item.text = '$(error) Felix: Cache error';
      this.item.backgroundColor = new vscode.ThemeColor('statusBarItem.errorBackground');
      this.item.tooltip = cacheFailure + ' See Felix Output for details.' + detail;
      return;
    }
    const cache = `Cache (${c.cache_mode ?? 'unknown'}): ${c.module_hits ?? 0}/${c.modules} modules reused, `
      + `${c.proof_hits ?? 0} proof hits, ${c.proof_repairs ?? 0} repairs.`;
    const solverNote = result.internalSolver
      ? ` | internal_solver: ${result.internalSolver.proved}/${result.internalSolver.calls} (${result.internalSolver.percent})`
      : '';

    if (verdict === 'verified') {
      this.item.text = `$(check) Felix: Verified (${sec}s)`;
      this.item.backgroundColor = undefined;
      this.item.tooltip = `Verified ${c.modules} module(s) in ${sec}s${solverNote}.\n${cache}\nFelix: ${result.felixSource}`;
    } else if (verdict === 'completed_with_authority') {
      const ax = c.authority?.source_axioms ?? 0;
      const om = c.authority?.omitted ?? 0;
      this.item.text = `$(warning) Felix: Checked (${sec}s, ${ax} ax / ${om} omitted)`;
      this.item.backgroundColor = new vscode.ThemeColor('statusBarItem.warningBackground');
      this.item.tooltip = `Completed with ${ax} source axioms and ${om} omitted proofs in ${sec}s${solverNote}.\n${cache}`;
    } else {
      this.item.text = `$(error) Felix: ${c.errors} error(s) (${sec}s)`;
      this.item.backgroundColor = new vscode.ThemeColor('statusBarItem.errorBackground');
      this.item.tooltip = `Outcome: ${c.outcome} (exit=${c.exit_code}, errors=${c.errors}) in ${sec}s. Click to re-verify.`;
    }
    if (declarations) {
      this.item.text += ` · ${declarations.status}`;
      this.item.tooltip += detail;
    }
  }

  public setError(message: string): void {
    this.item.text = '$(error) Felix: Failed';
    this.item.backgroundColor = new vscode.ThemeColor('statusBarItem.errorBackground');
    this.item.tooltip = message;
  }

  public dispose(): void {
    this.item.dispose();
  }
}
