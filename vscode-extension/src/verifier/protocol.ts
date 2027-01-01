import { StringDecoder } from 'node:string_decoder';

export interface FelixSpan {
  path: string;
  source_hash: string;
  precision: string;
  start_byte: number;
  end_byte: number;
  line: number;
  column: number;
  end_line: number;
  end_column: number;
}

export interface FelixUnprovedPremise {
  rule: string;
  position: number;
  term: string;
  status: string;
}

export interface FelixAtpAttempt {
  tier: number;
  mode: string;
  dialect: string;
  wall_budget_ms: number;
  elapsed_ms: number;
  status: string;
  problem_bytes: number;
  premise_ids: string[];
  premise_count: number;
  truncated: boolean;
}

export interface FelixSuggestion {
  candidate_id: string;
  basis: string;
  verification_status: string;
  edit_range: {
    path: string;
    start_byte: number;
    end_byte: number;
  };
  original: string;
  replacement: string;
  snapshot_id: string;
}

export interface FelixDiagnosticRecord {
  schema: 'felix-diagnostic-v1';
  type: 'diagnostic';
  operation: string;
  run_id: string;
  snapshot_id: string | null;
  source_graph_id?: string | null;
  code: string;
  severity: 'error' | 'warning' | string;
  phase: string;
  message: string;
  module: string | null;
  primary_span: FelixSpan | null;
  related_spans: FelixSpan[];
  declaration: string | null;
  step_path: string[];
  subgoal: number | null;
  goal: string | null;
  bindings: string[];
  hypotheses: string[];
  references: string[];
  matches: string[];
  unproved_premises: FelixUnprovedPremise[];
  limits: string[];
  truncated: boolean;
  found: string | null;
  expected: string[];
  help: string[];
  request_index: number | null;
  module_index: number | null;
  prepared_tiers: number;
  atp_attempts: FelixAtpAttempt[];
  suggestions: FelixSuggestion[];
}

export interface FelixAuthoritySummary {
  source_axioms: number;
  omitted: number;
  complete: boolean;
}

export type VerificationMode = 'normal' | 'replay' | 'fresh';

/** Work in the entry file only. A whole-module hit bypasses both declaration counters. */
export interface FelixDeclarationCache {
  total: number;
  reused: number;
  /** Attempted declarations, including a declaration that failed. */
  rechecked: number;
  source: 'official' | 'draft' | 'module' | 'none';
  reason: string;
}

export interface FelixCompleteRecord {
  schema: 'felix-diagnostic-v1';
  type: 'complete';
  operation: string;
  run_id: string;
  snapshot_id: string | null;
  source_graph_id?: string | null;
  base_snapshot_id?: string | null;
  source_files?: [string, string][];
  scope: string;
  outcome:
    | 'verified'
    | 'completed_with_authority'
    | 'rejected'
    | 'failed'
    | 'parsed'
    | 'scanned'
    | 'verified_for_snapshot'
    | 'not_verified'
    | 'refused'
    | string;
  exit_code: number;
  candidate_id: string | null;
  modules: number;
  blocked: number;
  errors: number;
  truncated: boolean;
  cache_mode?: VerificationMode | 'disabled';
  declaration_cache?: FelixDeclarationCache;
  verification_outcome?: 'verified' | 'completed_with_authority' | 'rejected' | 'failed' | null;
  module_hits?: number;
  published_modules?: number;
  proof_repairs?: number;
  cache_errors?: number;
  cache_write_errors?: number;
  solver_searches?: number;
  obvious_searches?: number;
  obvious_hits?: number;
  replay_calls?: number;
  replay_nodes?: number;
  certificate_hits?: number;
  proof_hits?: number;
  checked_modules?: number;
  obligations: number | null;
  live_atp: number | null;
  pending: number | null;
  authority: FelixAuthoritySummary | null;
  timing: {
    wall_ms: number;
    diagnostics_ms: number;
  };
}

export type FelixJsonlRecord = FelixDiagnosticRecord | FelixCompleteRecord;

export function verificationArgs(
  entry: string,
  store: string,
  jobs: number,
  mode: VerificationMode = 'normal',
  trial?: Pick<FelixSuggestion, 'candidate_id' | 'snapshot_id'>,
): string[] {
  const args = trial
    ? ['trial', entry, '--candidate', trial.candidate_id, '--snapshot', trial.snapshot_id]
    : [entry, '--store', store];
  if (!trial && mode !== 'normal') args.push('--' + mode);
  args.push('--diagnostic-format', 'jsonl', '--diagnostic-detail', 'full');
  if (jobs !== 0) args.push('--module-jobs', String(jobs));
  return args;
}

export function verificationResponse(
  records: FelixJsonlRecord[],
  code: number | null,
  mode: VerificationMode,
): { complete: FelixCompleteRecord; diagnostics: FelixDiagnosticRecord[] } {
  const complete = records.at(-1);
  const diagnostics = records.filter((r): r is FelixDiagnosticRecord => r.type === 'diagnostic');
  if (complete?.type !== 'complete' || complete.operation !== 'verify' ||
      !complete.run_id || complete.exit_code !== code || code === null ||
      (complete.cache_mode !== undefined && complete.cache_mode !== mode) ||
      diagnostics.length !== records.length - 1 ||
      diagnostics.some(d => d.operation !== 'verify' || d.run_id !== complete.run_id)) {
    throw new Error(`Inconsistent Felix verification result (exit code ${code}). See Felix Output.`);
  }
  return { complete, diagnostics };
}

export interface ModuleProgressEvent {
  current: number;
  total: number;
  modulePath: string;
  elapsedSec?: number;
  obligationCount?: number;
}

export interface InternalSolverSummary {
  calls: number;
  proved: number;
  percent: string;
  elapsedMs: number;
  proofNodes: number;
}

/**
 * Chunk-safe streaming line splitter for stdout/stderr pipes.
 */
export class LineSplitter {
  private buffer = '';
  private readonly decoder = new StringDecoder('utf8');

  push(chunk: string | Buffer): string[] {
    this.buffer += typeof chunk === 'string' ? this.decoder.end() + chunk : this.decoder.write(chunk);
    const lines: string[] = [];
    let idx = this.buffer.indexOf('\n');
    while (idx !== -1) {
      const line = this.buffer.slice(0, idx).replace(/\r$/, '');
      lines.push(line);
      this.buffer = this.buffer.slice(idx + 1);
      idx = this.buffer.indexOf('\n');
    }
    return lines;
  }

  flush(): string[] {
    this.buffer += this.decoder.end();
    if (this.buffer.length === 0) {
      return [];
    }
    const last = this.buffer.replace(/\r$/, '');
    this.buffer = '';
    return [last];
  }
}

/**
 * Parse a single JSONL line emitted by `felix --diagnostic-format jsonl`.
 */
export function parseJsonlRecord(line: string): FelixJsonlRecord | undefined {
  const trimmed = line.trim();
  if (!trimmed.startsWith('{')) {
    return undefined;
  }
  try {
    const parsed = JSON.parse(trimmed) as Partial<FelixJsonlRecord>;
    if (
      parsed &&
      parsed.schema === 'felix-diagnostic-v1' &&
      (parsed.type === 'diagnostic' || parsed.type === 'complete')
    ) {
      return parsed as FelixJsonlRecord;
    }
  } catch {
    return undefined;
  }
  return undefined;
}

const MODULE_PROGRESS_RE =
  /^\[module\s+(\d+)\/(\d+)\]\s+(.+?)(?:\s+\((\d+(?:\.\d+)?)s,\s+(\d+)\s+(?:solver obligations?|ATP)\))?$/;

export function isModuleTimeline(line: string): boolean {
  return line.startsWith('[FELIX_PROFILE] timeline_us ');
}

export function parseModuleProgress(line: string): ModuleProgressEvent | undefined {
  const m = MODULE_PROGRESS_RE.exec(line.trim());
  if (!m) {
    return undefined;
  }
  return {
    current: Number.parseInt(m[1], 10),
    total: Number.parseInt(m[2], 10),
    modulePath: m[3],
    elapsedSec: m[4] ? Number.parseFloat(m[4]) : undefined,
    obligationCount: m[5] ? Number.parseInt(m[5], 10) : undefined,
  };
}

const INTERNAL_SOLVER_RE =
  /\[FELIX_PROFILE\]\s+internal_solver\s+calls=(\d+)\s+proved=(\d+)\s+\(([^)]+)\)\s+elapsed=([0-9.]+)ms\s+work=\d+\s+proof_nodes=(\d+)/;

export function parseInternalSolverSummary(line: string): InternalSolverSummary | undefined {
  const m = INTERNAL_SOLVER_RE.exec(line);
  if (!m) {
    return undefined;
  }
  return {
    calls: Number.parseInt(m[1], 10),
    proved: Number.parseInt(m[2], 10),
    percent: m[3],
    elapsedMs: Number.parseFloat(m[4]),
    proofNodes: Number.parseInt(m[5], 10),
  };
}
