import { createHash } from 'node:crypto';
import { sourcePrefixBytes } from '../core/utf8Mapper';
import type { FelixCompleteRecord, FelixDiagnosticRecord, FelixJsonlRecord, FelixSuggestion } from './protocol';
import type { VerificationResult } from './verificationRunner';
import { fileKey, matchesSuggestion } from './snapshots';
import { matchesDisk } from './sourceWatches';
import { completionAuthority, verificationVerdict } from './verdict';

export interface Proposal {
  readonly entry: string;
  readonly suggestion: FelixSuggestion;
  readonly graph: string;
  readonly files: [string, string][];
  readonly target: number;
  readonly patchedHash: string;
  /** Offsets in the editor, which may have stripped the on-disk BOM. */
  readonly start: number;
  readonly end: number;
}

function sameFile(a: string, b: string): boolean {
  return a === b || fileKey(a) === fileKey(b);
}

function hasId(value: unknown): value is string {
  return typeof value === 'string' && value.trim().length > 0;
}

function cites(d: FelixDiagnosticRecord, s: FelixSuggestion, hash: string): boolean {
  const span = d.primary_span;
  return d.severity === 'error' && !!span && span.source_hash === hash && sameFile(span.path, s.edit_range.path)
    && span.start_byte === s.edit_range.start_byte && span.end_byte === s.edit_range.end_byte
    && d.suggestions.some(other => matchesSuggestion(other, s));
}

function candidateSource(c: FelixCompleteRecord, diagnostics: FelixDiagnosticRecord[]): boolean {
  const result = verificationVerdict({complete: c, diagnostics});
  return (result === 'rejected' || result === 'failed') && c.scope === 'complete_module_and_dependencies'
    && Number.isSafeInteger(c.errors) && c.errors > 0 && c.candidate_id == null;
}

// A CLI v1 trial is exactly one marker replacement in one explicit proof.
// The snapshot and candidate IDs are opaque: native paths, graph edges and
// toolchain identity are known to the CLI. The editor can independently
// compute the resulting bytes and check both ordered source inventories.
export function prepareProposal(
  owner: VerificationResult, suggestion: FelixSuggestion, text: string,
): Proposal | undefined {
  const {complete: c, entryPath: entry} = owner;
  const {source_files: files, source_graph_id: graph} = c;
  const {edit_range: range, original, replacement} = suggestion;
  if (owner.cancelled || !candidateSource(c, owner.diagnostics) || !hasId(graph) || !files?.length
      || owner.runId !== c.run_id || !hasId(c.run_id) || !hasId(c.snapshot_id)
      || c.snapshot_id !== suggestion.snapshot_id || !hasId(suggestion.candidate_id)
      || c.modules !== files.length || !sameFile(files[files.length - 1][0], entry)
      || !original || !replacement || replacement === original
      || !Number.isSafeInteger(range.start_byte) || !Number.isSafeInteger(range.end_byte)) return;
  const target = files.findIndex(([file]) => file === range.path);
  const index = target < 0 ? files.findIndex(([file]) => sameFile(file, range.path)) : target;
  if (index < 0) return;
  const hash = files[index][1];
  if (!owner.diagnostics.some(d => d.operation === 'verify' && d.run_id === c.run_id
      && d.snapshot_id === c.snapshot_id && d.source_graph_id === graph && cites(d, suggestion, hash))) return;
  const prefix = sourcePrefixBytes(text, hash);
  if (prefix === undefined) return;
  const start = range.start_byte - prefix, end = range.end_byte - prefix;
  const bytes = Buffer.from(text, 'utf8');
  if (start < 0 || start >= end || end > bytes.length
      || !bytes.subarray(start, end).equals(Buffer.from(original, 'utf8'))) return;
  const patchedHash = createHash('sha256').update(prefix ? '\uFEFF' : '')
    .update(bytes.subarray(0, start)).update(replacement).update(bytes.subarray(end)).digest('hex');
  const candidate = {...suggestion, edit_range: {...range}};
  return {entry, suggestion: candidate, graph, files, target: index, patchedHash, start, end};
}

interface OpenSource {
  readonly fileName: string;
  readonly isDirty: boolean;
  getText(): string;
}

// Watch events can arrive after a process exits or a notification is clicked.
// Recheck all sources before announcing success and again before applying it.
export async function proposalIsCurrent(
  proposal: Proposal, current: () => boolean, documents: () => Iterable<OpenSource>,
): Promise<boolean> {
  if (!current() || !await matchesDisk(proposal.files, current)) return false;
  const sources = new Map(proposal.files.map(([file, hash]) => [fileKey(file), hash]));
  for (const doc of documents()) {
    const hash = sources.get(fileKey(doc.fileName));
    if (hash && (doc.isDirty || sourcePrefixBytes(doc.getText(), hash) === undefined)) return false;
  }
  return current();
}

function stageDiagnostics(records: FelixJsonlRecord[], c: FelixCompleteRecord): FelixDiagnosticRecord[] {
  return records.map(d => {
    if (d.type !== 'diagnostic' || d.run_id !== c.run_id || d.operation !== c.operation
        || d.snapshot_id !== c.snapshot_id || d.source_graph_id !== c.source_graph_id) {
      throw new Error('Interleaved or inconsistent trial records.');
    }
    return d;
  });
}

function matchesInventory(c: FelixCompleteRecord, p: Proposal, patched: boolean): boolean {
  const files = c.source_files;
  return !!files && files.length === p.files.length && c.modules === files.length
    && files.every(([file, hash], i) => sameFile(file, p.files[i][0])
      && hash === (patched && i === p.target ? p.patchedHash : p.files[i][1]));
}

export function trialResponse(
  records: FelixJsonlRecord[], processExit: number | null, p: Proposal,
): FelixCompleteRecord {
  const split = records.findIndex(r => r.type === 'complete');
  const base = records[split], trial = records.at(-1);
  const s = p.suggestion;
  // Even a successful trial exits with the *original* failure code. A
  // previously failing entry which now passes refuses the stale trial with 2.
  if (base?.type !== 'complete' || base.operation !== 'verify'
      || trial?.type !== 'complete' || trial.operation !== 'trial'
      || !hasId(base.run_id) || trial.run_id !== base.run_id
      || trial.base_snapshot_id !== s.snapshot_id || trial.candidate_id !== s.candidate_id
      || processExit !== (base.exit_code || 2)) {
    throw new Error('Mismatched or incomplete trial response.');
  }
  const before = stageDiagnostics(records.slice(0, split), base);
  const after = stageDiagnostics(records.slice(split + 1, -1), trial);
  if (trial.outcome === 'refused' && trial.exit_code === 2
      && verificationVerdict({complete: base, diagnostics: before}) !== 'invalid'
      && after.some(d => d.code === 'TRIAL_REFUSED')) return trial;
  if (!candidateSource(base, before) || base.snapshot_id !== s.snapshot_id
      || base.source_graph_id !== p.graph || !matchesInventory(base, p, false)
      || !before.some(d => cites(d, s, p.files[p.target][1]))) {
    throw new Error('Trial does not reproduce the requested entry, snapshot and candidate.');
  }
  // A failure before the second scan binds a graph carries no patched sources.
  const failed = (trial.exit_code === 1 || trial.exit_code === 2) && !trial.authority?.complete;
  if (trial.outcome === 'not_verified' && failed && !trial.snapshot_id && !trial.source_graph_id
      && !trial.source_files) return trial;
  if (!hasId(trial.snapshot_id) || trial.snapshot_id === base.snapshot_id
      || !hasId(trial.source_graph_id) || trial.source_graph_id === p.graph
      || !matchesInventory(trial, p, true)) {
    throw new Error('Trial does not match the proposed source bytes. Verify again with a current Felix build.');
  }
  if (trial.outcome === 'not_verified'
      && (failed || completionAuthority(trial) === 'completed_with_authority')) return trial;
  if (trial.outcome !== 'verified_for_snapshot' || completionAuthority(trial) !== 'verified'
      || after.some(d => d.severity !== 'warning')) {
    throw new Error('Inconsistent trial verdict.');
  }
  return trial;
}
