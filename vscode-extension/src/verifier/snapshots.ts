import fs from 'node:fs';
import path from 'node:path';
import { matchesDisk } from './sourceWatches';
import { verificationVerdict } from './verdict';
import type { FelixSuggestion } from './protocol';
import type { VerificationResult } from './verificationRunner';

// Preserve case on case-sensitive Windows directories and APFS volumes.
// Never use the basename, a folded string, or a symlink's spelling as an ID.
export function fileKey(file: string): string {
  const absolute = path.resolve(file);
  try {
    return fs.realpathSync.native(absolute);
  } catch {
    return absolute;
  }
}

export function matchesSuggestion(a: FelixSuggestion, b: FelixSuggestion): boolean {
  return a.candidate_id === b.candidate_id && a.snapshot_id === b.snapshot_id
    && fileKey(a.edit_range.path) === fileKey(b.edit_range.path)
    && a.edit_range.start_byte === b.edit_range.start_byte
    && a.edit_range.end_byte === b.edit_range.end_byte
    && a.original === b.original && a.replacement === b.replacement;
}

export interface Request {
  readonly entry: string;
  readonly runtime: string;
  readonly versions: ReadonlyMap<string, number>;
}

type State = {
  request: Request;
  files?: Set<string>;
  result?: VerificationResult;
  diskEvent?: boolean;
  validated?: VerificationResult;
};

function sourceKeys(request: Request, files: [string, string][]): Set<string> {
  const keys = new Set([request.entry]);
  for (const [file] of files) {
    keys.add(path.resolve(file));
    keys.add(fileKey(file));
  }
  return keys;
}

export class SnapshotBook {
  private readonly states = new Map<string, State>();

  begin(entryPath: string, runtime: string, versions: ReadonlyMap<string, number>): Request {
    const entry = fileKey(entryPath);
    const request = {entry, runtime, versions};
    this.states.set(entry, {request});
    return request;
  }

  current(request: Request): boolean {
    return this.states.get(request.entry)?.request === request;
  }

  result(entryPath: string): VerificationResult | undefined {
    return this.states.get(fileKey(entryPath))?.result;
  }

  // A save notification can arrive after "Save & Verify" starts. Once the
  // request's actual dependency list arrives, fence it BEFORE the first read
  // so changes during the scan invalidate it even for already-read files.
  async checkDisk(request: Request, result: VerificationResult): Promise<boolean> {
    const state = this.states.get(request.entry);
    if (!state || state.request !== request || state.files) return false;
    const files = result.complete.source_files ?? [];
    state.files = sourceKeys(request, files);
    if (!files.length) return !state.diskEvent;
    if (!await matchesDisk(files, () => this.current(request))) return false;
    if (!this.current(request)) return false;
    state.validated = result;
    return true;
  }

  abandon(request: Request): void {
    if (this.current(request)) this.states.delete(request.entry);
  }

  publish(request: Request, result: VerificationResult, runtime: string,
          documents: Iterable<readonly [string, {version: number; dirty: boolean}]>): boolean {
    const state = this.states.get(request.entry);
    if (!state || state.request !== request || state.result ||
        ((state.diskEvent || (state.files && result.complete.source_files?.length))
          && state.validated !== result)) return false;
    const c = result.complete;
    const files = c.source_files || [];
    const verdict = verificationVerdict(result);
    const valid = verdict !== 'invalid' && fileKey(result.entryPath) === request.entry
      && request.runtime === runtime
      && c.run_id === result.runId && !!c.run_id
      && result.diagnostics.every(r => r.operation === 'verify' && r.run_id === c.run_id
          && r.snapshot_id === c.snapshot_id && r.source_graph_id === c.source_graph_id);
    // A scan failure has no graph. It may deliver an error, never a green
    // status. An old CLI missing the graph cannot authorize live decorations.
    const success = verdict === 'verified' || verdict === 'completed_with_authority';
    const graph = !!c.source_graph_id && !!c.snapshot_id && files.length > 0
      && fileKey(files[files.length - 1][0]) === request.entry;
    if (!valid || (success && (!graph || c.modules !== files.length))) return false;
    const sources = state.validated === result && state.files ? state.files : sourceKeys(request, files);
    for (const d of result.diagnostics) {
      if (d.primary_span) sources.add(fileKey(d.primary_span.path));
    }
    // Distinct editor buffers may name the same physical file. Compare each
    // buffer with its own starting version, then match it to the source graph.
    for (const [file, doc] of documents) {
      const version = request.versions.get(file);
      if ((doc.dirty || (version !== undefined && doc.version !== version))
          && (sources.has(file) || sources.has(fileKey(file)))) {
        return false;
      }
    }
    this.states.set(request.entry, {request, files: sources, result});
    return true;
  }

  revoke(pathname?: string, event: 'edit' | 'disk' = 'edit'): string[] {
    const key = pathname && fileKey(pathname);
    const affected = [];
    for (const [entry, state] of this.states) {
      // Only a content notification can be resolved by byte comparison.
      // Editor edits and new/deleted import candidates revoke immediately.
      if (event === 'disk' && key && !state.files) {
        state.diskEvent = true;
        continue;
      }
      if (!key || !state.files || state.files.has(key) || state.files.has(path.resolve(pathname!))) {
        this.states.delete(entry);
        affected.push(entry);
      }
    }
    return affected;
  }
}
