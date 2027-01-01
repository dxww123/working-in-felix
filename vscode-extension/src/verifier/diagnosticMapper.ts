import fs from 'node:fs';
import path from 'node:path';
import * as vscode from 'vscode';
import {
  scalarLineColToUtf16,
  sourcePrefixBytes,
  utf8ByteRangeToRange,
} from '../core/utf8Mapper';
import type { FelixDiagnosticRecord, FelixSpan } from './protocol';
import type { VerificationResult } from './verificationRunner';
import { fileKey, SnapshotBook, matchesSuggestion, type Request } from './snapshots';
import type { FelixSuggestion } from './protocol';

export interface MappedDiagnosticEntry {
  entryPath: string;
  uri: vscode.Uri;
  diagnostic: vscode.Diagnostic;
  record: FelixDiagnosticRecord;
}

function readDocumentTextSync(filePath: string): string | undefined {
  const open = vscode.workspace.textDocuments.find(
    (d) => d.uri.scheme === 'file' && fileKey(d.fileName) === fileKey(filePath),
  );
  if (open) {
    return open.getText();
  }
  try {
    return fs.readFileSync(filePath, 'utf8');
  } catch {
    return undefined;
  }
}

export function spanToVscodeRange(span: FelixSpan, text?: string): vscode.Range {
  if (text !== undefined) {
    const offset = span.precision === 'reference' ? sourcePrefixBytes(text, span.source_hash) ?? 0 : 0;
    const r = utf8ByteRangeToRange(text, span.start_byte - offset, span.end_byte - offset);
    const start = new vscode.Position(r.start.line, r.start.character);
    const end = new vscode.Position(r.end.line, r.end.character);
    if (start.isEqual(end)) {
      return new vscode.Range(start, start.translate(0, 1));
    }
    return new vscode.Range(start, end);
  }
  const start = new vscode.Position(Math.max(0, span.line - 1), Math.max(0, span.column - 1));
  const end = new vscode.Position(Math.max(0, span.end_line - 1), Math.max(0, span.end_column - 1));
  if (start.isEqual(end)) {
    return new vscode.Range(start, start.translate(0, 1));
  }
  return new vscode.Range(start, end);
}

export function spanToVscodeRangeWithScalarFallback(span: FelixSpan, text?: string): vscode.Range {
  if (text !== undefined) {
    if (span.start_byte >= 0 && span.end_byte >= span.start_byte) {
      return spanToVscodeRange(span, text);
    }
    const s = scalarLineColToUtf16(text, span.line, span.column);
    const e = scalarLineColToUtf16(text, span.end_line, span.end_column);
    return new vscode.Range(new vscode.Position(s.line, s.character), new vscode.Position(e.line, e.character));
  }
  return spanToVscodeRange(span);
}

export class FelixDiagnosticStore implements vscode.Disposable {
  private readonly collection = vscode.languages.createDiagnosticCollection('felix');
  private readonly recordsByUri = new Map<string, MappedDiagnosticEntry[]>();
  private readonly snapshots = new SnapshotBook();
  private readonly displayed = new Map<string, MappedDiagnosticEntry[]>();

  public begin(entry: string, runtime: string): Request {
    const versions = new Map(vscode.workspace.textDocuments
      .filter(d => d.uri.scheme === 'file')
      .map(d => [d.fileName, d.version]));
    const request = this.snapshots.begin(entry, runtime, versions);
    this.displayed.delete(request.entry);
    this.refreshCollection();
    return request;
  }

  public current(request: Request): boolean {
    return this.snapshots.current(request);
  }

  public checkDisk(request: Request, result: VerificationResult): Promise<boolean> {
    return this.snapshots.checkDisk(request, result);
  }

  public abandon(request: Request): void {
    this.snapshots.abandon(request);
  }

  public revoke(file?: string, event?: 'edit' | 'disk'): string[] {
    const removed = this.snapshots.revoke(file, event);
    for (const entry of removed) this.displayed.delete(entry);
    if (removed.length) this.refreshCollection();
    return removed;
  }

  public suggestionOwner(s: FelixSuggestion): VerificationResult | undefined {
    for (const entry of this.getEntriesForUri(vscode.Uri.file(s.edit_range.path))) {
      const owner = this.getLastResult(entry.entryPath);
      if (owner?.complete.source_graph_id && owner.complete.snapshot_id === s.snapshot_id &&
          entry.record.suggestions.some(candidate => matchesSuggestion(candidate, s))) return owner;
    }
    return undefined;
  }

  public publish(request: Request, result: VerificationResult, runtime: string): boolean {
    const documents = vscode.workspace.textDocuments
      .filter(d => d.uri.scheme === 'file')
      .map(d => [d.fileName, {version: d.version, dirty: d.isDirty}] as const);
    if (!this.snapshots.publish(request, result, runtime, documents)) return false;
    const entries: MappedDiagnosticEntry[] = [];

    for (const rec of result.diagnostics) {
      const targetPath = rec.primary_span?.path || rec.module || result.entryPath;
      const uri = vscode.Uri.file(path.resolve(targetPath));
      const text = readDocumentTextSync(uri.fsPath);

      const range = rec.primary_span
        ? spanToVscodeRangeWithScalarFallback(rec.primary_span, text)
        : new vscode.Range(new vscode.Position(0, 0), new vscode.Position(0, 1));

      const parts: string[] = [rec.message];
      if (rec.goal) {
        parts.push(`Goal: ${rec.goal}`);
      }
      if (rec.help.length > 0) {
        parts.push(`Help: ${rec.help[0]}`);
      }

      const severity =
        rec.severity === 'warning'
          ? vscode.DiagnosticSeverity.Warning
          : vscode.DiagnosticSeverity.Error;

      const diag = new vscode.Diagnostic(range, parts.join('\n'), severity);
      diag.source = 'felix';
      diag.code = rec.code;

      if (rec.related_spans.length > 0) {
        diag.relatedInformation = rec.related_spans.map((rs) => {
          const rUri = vscode.Uri.file(path.resolve(rs.path || targetPath));
          const rText = readDocumentTextSync(rUri.fsPath);
          const rRange = spanToVscodeRangeWithScalarFallback(rs, rText);
          return new vscode.DiagnosticRelatedInformation(
            new vscode.Location(rUri, rRange),
            `Related (${rs.precision})`,
          );
        });
      }

      entries.push({ entryPath: result.entryPath, uri, diagnostic: diag, record: rec });
    }
    this.displayed.set(request.entry, entries);
    this.refreshCollection();
    return true;
  }

  private refreshCollection(): void {
    this.collection.clear();
    this.recordsByUri.clear();
    for (const entries of this.displayed.values()) {
      for (const entry of entries) {
        const key = fileKey(entry.uri.fsPath);
        const bucket = this.recordsByUri.get(key) ?? [];
        bucket.push(entry);
        this.recordsByUri.set(key, bucket);
      }
    }
    for (const entries of this.recordsByUri.values()) {
      this.collection.set(entries[0].uri, entries.map(e => e.diagnostic));
    }
  }

  public getEntriesForUri(uri: vscode.Uri): MappedDiagnosticEntry[] {
    return this.recordsByUri.get(fileKey(uri.fsPath)) ?? [];
  }

  public getLastResult(entryPath: string): VerificationResult | undefined {
    return this.snapshots.result(entryPath);
  }

  public clear(): void {
    this.revoke();
  }

  public dispose(): void {
    this.collection.dispose();
  }
}
