import type { FelixCompleteRecord } from './protocol';
import type { VerificationResult } from './verificationRunner';

export type VerificationVerdict =
  'verified' | 'completed_with_authority' | 'rejected' | 'failed' | 'invalid';

// The CLI reports the authority of the entire dependency graph. An empty
// diagnostic list conveys no information about axioms or omitted proofs.
export function completionAuthority(c: FelixCompleteRecord):
    'verified' | 'completed_with_authority' | 'invalid' {
  const a = c.authority;
  if (c.scope !== 'complete_module_and_dependencies' || c.exit_code !== 0
      || c.errors !== 0 || c.blocked !== 0 || c.pending !== 0 || c.truncated !== false
      || a?.complete !== true
      || !Number.isSafeInteger(a.source_axioms) || a.source_axioms < 0
      || !Number.isSafeInteger(a.omitted) || a.omitted < 0) return 'invalid';
  return a.source_axioms === 0 && a.omitted === 0 ? 'verified' : 'completed_with_authority';
}

export function verificationVerdict(
  result: Pick<VerificationResult, 'complete' | 'diagnostics' | 'cancelled'>,
): VerificationVerdict {
  const c = result.complete;
  if (result.cancelled || c.type !== 'complete' || c.operation !== 'verify') return 'invalid';
  switch (c.outcome) {
    case 'verified':
    case 'completed_with_authority':
      if ((c.cache_write_errors ?? 0) !== 0 ||
          (c.verification_outcome != null && c.verification_outcome !== c.outcome)) return 'invalid';
      if (result.diagnostics.some(d => d.severity !== 'warning')) return 'invalid';
      return c.outcome === completionAuthority(c) ? c.outcome : 'invalid';
    case 'rejected':
    case 'failed':
      return c.exit_code === (c.outcome === 'rejected' ? 1 : 2) && !c.authority?.complete
        ? c.outcome : 'invalid';
    default:
      return 'invalid';
  }
}

export function cacheFailureText(c: FelixCompleteRecord): string | undefined {
  if (c.outcome !== 'failed' || c.exit_code !== 2) return undefined;
  if ((c.cache_write_errors ?? 0) > 0) {
    switch (c.verification_outcome) {
      case 'verified': return 'Proofs verified, but writing the cache failed.';
      case 'completed_with_authority':
        return 'Checking finished with source axioms or omitted proofs, but writing the cache failed.';
      default: return 'Writing the verification cache failed.';
    }
  }
  if ((c.cache_errors ?? 0) > 0) return 'Felix could not use the verification cache.';
  return undefined;
}

/** Optional presentation data shared by the Proof view and status bar.
 * Ignore missing or inconsistent counters without changing the verdict. */
export function declarationCacheText(c: FelixCompleteRecord):
    { status: string; detail: string } | undefined {
  const cache = c.declaration_cache;
  if (!cache || cache.reason === 'not_checked') return undefined;
  const { total, reused, rechecked, source } = cache;
  if (![total, reused, rechecked].every(n => Number.isSafeInteger(n) && n >= 0)
      || reused + rechecked > total || typeof cache.reason !== 'string') return undefined;
  if (source !== 'none' && c.cache_mode && c.cache_mode !== 'normal') return undefined;

  const count = `${total} declaration${total === 1 ? '' : 's'}`;
  // An exact export hit skipped the declaration pipeline entirely.
  if (source === 'module') {
    if (reused || rechecked) return undefined;
    return { status: 'module hit', detail: `Whole module reused · ${count}` };
  }

  const remaining = total - reused - rechecked;
  const parts = [count];
  const stopped = c.outcome === 'rejected' || c.outcome === 'failed';
  const work = `${rechecked} ${stopped ? 'attempted' : 'rechecked'}`;
  let status = work;
  if (source === 'official' || source === 'draft') {
    if (!reused) return undefined;
    const origin = source === 'draft' ? 'draft' : 'last successful check';
    parts.push(`${reused} reused from ${origin}`);
    status = `${reused}/${total} reused`;
  } else if (source === 'none' && reused === 0) {
    if (c.cache_mode === 'normal' && total) {
      parts.push('0 reused');
      status = `0/${total} reused`;
      if (cache.reason === 'context') parts.push('verification context changed');
      if (cache.reason === 'invalid') parts.push('unusable cached prefix');
    }
  } else {
    return undefined;
  }
  parts.push(work);
  if (remaining) parts.push(`${remaining} not reached`);
  return { status, detail: parts.join(' · ') };
}

export function proofStateText(verdict: VerificationVerdict): string {
  switch (verdict) {
    case 'verified': return 'All obligations in this module and its dependencies are verified cleanly.';
    case 'completed_with_authority': return 'This check depends on source axioms or omitted proofs.';
    case 'rejected': return 'Verification rejected the proof.';
    case 'failed': return 'Verification could not finish.';
    case 'invalid': return 'The verifier returned an inconsistent result. Verify again.';
  }
}
