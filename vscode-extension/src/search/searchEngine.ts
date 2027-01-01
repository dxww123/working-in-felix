import { CONSTRUCT_KINDS, DEF_GROUP_KINDS, PROOF_KINDS } from './models';
import type {
  KindFilterGroup,
  SearchCommandKind,
  SearchFilterOptions,
  SearchResponse,
  SearchResultItem,
} from './models';
import type { IndexedDocRecord, SearchIndexStore } from './indexStore';
import {
  commandBase,
  compactText,
  DEFAULT_TERMINOLOGY,
  normalizeLookup,
  parseInlineQueryFilters,
  tokenize,
  type Terminology,
} from './text';

const NOTATION_GROUP_KINDS = new Set<SearchCommandKind>(['notation', 'phrase', 'lexicon']);

const SPECIALIZED_RE = /\b(?:specialised|specialized)\s+to\b/i;

const GENERIC_NAMESPACE_TOKENS = new Set([
  'algebra', 'analysis', 'field', 'group', 'measure', 'module',
  'nat', 'order', 'ring', 'set', 'space', 'topology',
]);

const DOMAIN_ACRONYMS = new Set(['ufd', 'pid']);

const AUXILIARY_TOKENS = new Set([
  'adjoin', 'atomic', 'data', 'elim', 'guards', 'intro', 'product',
  'refl', 'symm', 'trans',
]);

const CORE_SKIP_TOKENS = new Set([
  'build', 'calculate', 'compute', 'construct', 'create', 'define', 'find',
  'give', 'instantiate', 'look', 'need', 'prove', 'search', 'show', 'want',
  '创建', '构造', '新建', '定义', '证明', '求证', '查询', '搜索', '寻找', '计算', '给出',
]);

const CONSTRUCT_INTENT_RE =
  /创建|构造|新建|定义|符号|记号|\b(?:construct|create|define|build|instantiate|notation|operator)\b/i;

const PROVE_INTENT_RE =
  /证明|求证|推出|定理|引理|\b(?:prove|proof|theorem|lemma|show|implies?|attains?|attained|attaining|stabilizes?|stabilized|stabilizing)\b|\bunique\s+factorization(?!\s+domains?)\b|\b(?:equality|equalities|eq)\b|\bup\s+to\s+associates\b/i;

function sameLemma(left: string, right: string): boolean {
  if (left === right) return true;
  if (left.startsWith(right) || right.startsWith(left)) return true;
  let common = 0;
  const minLen = Math.min(left.length, right.length);
  while (common < minLen && left.charCodeAt(common) === right.charCodeAt(common)) {
    common++;
  }
  return common >= 6 && common >= 0.75 * minLen;
}

function buildCoreGroups(tokens: string[], limit = 2): string[][] {
  const groups: string[][] = [];
  for (const token of tokens) {
    if (CORE_SKIP_TOKENS.has(token)) continue;
    let merged = false;
    for (const group of groups) {
      if (group.some((member) => sameLemma(token, member))) {
        group.push(token);
        merged = true;
        break;
      }
    }
    if (!merged && groups.length < limit) {
      groups.push([token]);
    }
  }
  return groups;
}

function bigramKey(a: string, b: string): string {
  return `${a}\x00${b}`;
}

function computePhraseWeight(
  queryBigrams: Set<string>,
  fieldTokens: string[],
  idf: Map<string, number>,
): number {
  if (queryBigrams.size === 0 || fieldTokens.length < 2) return 0;
  let sum = 0;
  const matched = new Set<string>();
  for (let i = 0; i < fieldTokens.length - 1; i++) {
    const key = bigramKey(fieldTokens[i], fieldTokens[i + 1]);
    if (queryBigrams.has(key) && !matched.has(key)) {
      matched.add(key);
      sum += (idf.get(fieldTokens[i]) ?? 1.0) + (idf.get(fieldTokens[i + 1]) ?? 1.0);
    }
  }
  return sum;
}

function matchesKindGroup(kind: SearchCommandKind, group: KindFilterGroup): boolean {
  if (group === 'all') return true;
  if (group === 'notation') return NOTATION_GROUP_KINDS.has(kind);
  if (group === 'def') return DEF_GROUP_KINDS.has(kind);
  if (group === 'thm') return PROOF_KINDS.has(kind);
  return true;
}

function matchesNamespace(docNamespace: string, filterNs?: string): boolean {
  if (!filterNs) return true;
  const norm = filterNs.replace(/^\/+|\/+$/g, '').toLowerCase();
  if (!norm) return true;
  const docNs = docNamespace.toLowerCase();
  return docNs === norm || docNs.startsWith(`${norm}/`);
}

interface CandidateEntry {
  idx: number;
  mode: 'exact' | 'prefix' | 'and' | 'label-prefix' | 'or';
}

export class FelixSearchEngine {
  constructor(
    private readonly store: SearchIndexStore,
    private terminology: Terminology = DEFAULT_TERMINOLOGY,
  ) {}

  public setTerminology(terminology: Terminology): void {
    this.terminology = terminology;
    this.store.setTerminology(terminology);
  }

  public search(rawQuery: string, options: SearchFilterOptions = {}): SearchResponse {
    const started = performance.now();
    const inline = parseInlineQueryFilters(rawQuery);
    const effectiveQuery = compactText(inline.query);
    const kindGroup: KindFilterGroup = inline.kindGroup ?? options.kindGroup ?? 'all';
    const namespace = inline.namespace ?? options.namespace;
    const importedOnly = inline.importedOnly ?? options.importedOnly ?? false;
    const limit = Math.max(1, Math.min(100, options.limit ?? 20));
    const currentFile = options.currentFile;

    const appliedFilters = { kindGroup, namespace, importedOnly };
    const stats = this.store.getStats();

    if (!effectiveQuery) {
      return {
        query: rawQuery,
        effectiveQuery,
        appliedFilters,
        confidence: 'high',
        missingCoreTerms: [],
        results: [],
        partialResults: [],
        timingMs: Number((performance.now() - started).toFixed(2)),
        stats,
      };
    }

    const tokens = tokenize(effectiveQuery, this.terminology);
    const intentQuery = this.terminology.expand(effectiveQuery);
    const idf = new Map<string, number>();
    for (const tok of tokens) {
      idf.set(tok, this.store.getTokenIdf(tok));
    }

    const candidates = this.collectCandidates(
      effectiveQuery,
      tokens,
      idf,
      kindGroup,
      namespace,
      importedOnly,
      currentFile,
      options.excludeFile,
      limit,
    );

    const records = this.store.getAllRecords();
    const scored: Array<{ item: SearchResultItem; unionTokens: Set<string>; mode: CandidateEntry['mode'] }> = [];

    for (const cand of candidates.values()) {
      const rec = records[cand.idx];
      const visibility = this.store.resolveVisibility(rec.doc, currentFile);
      const usageCount = this.store.getUsageCount(rec.doc);
      const { score, reasons } = this.scoreCandidate(
        effectiveQuery,
        tokens,
        idf,
        rec,
        visibility,
        usageCount,
        intentQuery,
        options.intendedKind,
      );
      const linkedDeclaration = rec.doc.declarationId
        ? this.store.getRecordById(rec.doc.declarationId)?.doc
        : undefined;

      scored.push({
        item: {
          doc: rec.doc,
          linkedDeclaration,
          score: Math.round(score * 10) / 10,
          reasons: reasons.slice(0, 4),
          visibility,
          usageCount,
        },
        unionTokens: rec.unionTokens,
        mode: cand.mode,
      });
    }

    scored.sort((a, b) => {
      if (b.item.score !== a.item.score) return b.item.score - a.item.score;
      if (a.item.doc.command.length !== b.item.doc.command.length) {
        return a.item.doc.command.length - b.item.doc.command.length;
      }
      const cmdCmp = a.item.doc.command.toLowerCase().localeCompare(b.item.doc.command.toLowerCase());
      if (cmdCmp !== 0) return cmdCmp;
      return a.item.doc.id.localeCompare(b.item.doc.id);
    });

    const coreGroups = buildCoreGroups(tokens, 2);
    const hasExactOrPrefix = scored.some((s) => s.mode === 'exact' || s.mode === 'prefix');

    let confidence: 'high' | 'low' = 'high';
    let missingCoreTerms: string[] = [];
    let results: SearchResultItem[] = [];
    let partialResults: SearchResultItem[] = [];

    if (hasExactOrPrefix || coreGroups.length === 0) {
      results = scored.slice(0, limit).map((s) => s.item);
    } else {
      const confident = scored.filter((s) =>
        coreGroups.every((group) => group.some((tok) => s.unionTokens.has(tok))),
      );
      if (confident.length > 0) {
        results = confident.slice(0, limit).map((s) => s.item);
      } else {
        confidence = 'low';
        // Compute missing core terms against the best partial match
        let bestHits = -1;
        let bestUnion = new Set<string>();
        for (const s of scored) {
          let hits = 0;
          for (const g of coreGroups) {
            if (g.some((tok) => s.unionTokens.has(tok))) hits++;
          }
          if (hits > bestHits) {
            bestHits = hits;
            bestUnion = s.unionTokens;
          }
        }
        missingCoreTerms = coreGroups
          .filter((g) => !g.some((tok) => bestUnion.has(tok)))
          .map((g) => g[0]);
        // For human UI, expose bounded partial matches separately so users see helpful hints
        partialResults = scored.slice(0, Math.min(limit, 8)).map((s) => s.item);
      }
    }

    return {
      query: rawQuery,
      effectiveQuery,
      appliedFilters,
      confidence,
      missingCoreTerms,
      results,
      partialResults,
      timingMs: Number((performance.now() - started).toFixed(2)),
      stats,
    };
  }

  private collectCandidates(
    query: string,
    tokens: string[],
    idf: Map<string, number>,
    kindGroup: KindFilterGroup,
    namespace: string | undefined,
    importedOnly: boolean,
    currentFile: string | undefined,
    excludeFile: string | undefined,
    limit: number,
  ): Map<number, CandidateEntry> {
    const records = this.store.getAllRecords();
    const candidates = new Map<number, CandidateEntry>();
    const candidateCap = Math.max(80, Math.min(300, limit * 15));

    const passesFilter = (idx: number): boolean => {
      const rec = records[idx];
      if (excludeFile && rec.doc.sourcePath === excludeFile) return false;
      if (!matchesKindGroup(rec.doc.kind, kindGroup)) return false;
      if (!matchesNamespace(rec.doc.namespace, namespace)) return false;
      if (importedOnly && currentFile) {
        const vis = this.store.resolveVisibility(rec.doc, currentFile);
        if (vis !== 'visible' && vis !== 'same_file') return false;
      }
      return true;
    };

    const addCandidate = (idx: number, mode: CandidateEntry['mode']): boolean => {
      if (candidates.has(idx) || !passesFilter(idx)) return false;
      candidates.set(idx, { idx, mode });
      return true;
    };

    const folded = normalizeLookup(query);
    const baseFolded = normalizeLookup(commandBase(query));

    // 1. Exact command / label / base lookups
    for (const idx of this.store.getExactCommandIndices(folded)) addCandidate(idx, 'exact');
    for (const idx of this.store.getExactLabelIndices(folded)) addCandidate(idx, 'exact');
    for (const idx of this.store.getExactBaseIndices(folded)) addCandidate(idx, 'exact');
    if (baseFolded !== folded) {
      for (const idx of this.store.getExactCommandIndices(baseFolded)) addCandidate(idx, 'exact');
      for (const idx of this.store.getExactBaseIndices(baseFolded)) addCandidate(idx, 'exact');
    }

    // 2. Prefix lookup for single-word queries (e.g. `\realCoord`, `membership_rec`)
    if (!/\s/.test(query) && folded.length >= 2) {
      let prefixCount = 0;
      for (let idx = 0; idx < records.length; idx++) {
        const rec = records[idx];
        if (
          rec.commandFold.startsWith(folded) ||
          rec.commandBaseFold.startsWith(folded) ||
          rec.labelFold.startsWith(folded) ||
          (folded.startsWith('\\') && rec.labelFold.startsWith(folded.slice(1)))
        ) {
          if (addCandidate(idx, 'prefix')) prefixCount++;
          if (prefixCount >= candidateCap) break;
        }
      }
    }

    if (tokens.length === 0) {
      return candidates;
    }

    // 3. Lemma-grouped AND intersection: inflectional variants (e.g. `topologic` + `topology`
    // from `拓扑空间`) form one OR-group so a document only needs one form per concept.
    const lemmaGroups: string[][] = [];
    for (const tok of tokens) {
      let placed = false;
      for (const g of lemmaGroups) {
        if (g.some((m) => sameLemma(tok, m))) {
          g.push(tok);
          placed = true;
          break;
        }
      }
      if (!placed) {
        lemmaGroups.push([tok]);
      }
    }

    const groupSets: Set<number>[] = [];
    let allGroupsNonEmpty = true;
    for (const g of lemmaGroups) {
      const union = new Set<number>();
      for (const tok of g) {
        const postings = this.store.getPostings(tok);
        if (postings) {
          for (const idx of postings) union.add(idx);
        }
      }
      if (union.size === 0) {
        allGroupsNonEmpty = false;
        break;
      }
      groupSets.push(union);
    }

    if (allGroupsNonEmpty && groupSets.length > 0) {
      groupSets.sort((a, b) => a.size - b.size);
      const smallest = groupSets[0];
      const rest = groupSets.slice(1);
      for (const idx of smallest) {
        let allMatch = true;
        for (const s of rest) {
          if (!s.has(idx)) {
            allMatch = false;
            break;
          }
        }
        if (allMatch) {
          addCandidate(idx, 'and');
          if (candidates.size >= candidateCap) break;
        }
      }
    }

    const andCount = candidates.size;

    // 4. Label/name pair match: check both leading 2 tokens (English head-first) AND
    // top-2 highest-IDF tokens (Chinese modifier-first, e.g. "拓扑空间的博雷尔σ代数").
    if (tokens.length >= 2) {
      const pairs: Array<[string, string]> = [[tokens[0], tokens[1]]];
      const byIdf = [...tokens].sort((a, b) => (idf.get(b) ?? 1.0) - (idf.get(a) ?? 1.0));
      if (byIdf.length >= 2 && (byIdf[0] !== tokens[0] || byIdf[1] !== tokens[1])) {
        pairs.push([byIdf[0], byIdf[1]]);
      }
      for (const [t0, t1] of pairs) {
        const p0 = this.store.getLabelNamePostings(t0);
        const p1 = this.store.getLabelNamePostings(t1);
        if (!p0 || !p1) continue;
        const [smaller, larger] = p0.size <= p1.size ? [p0, p1] : [p1, p0];
        let added = 0;
        for (const idx of smaller) {
          if (larger.has(idx) && addCandidate(idx, 'label-prefix')) {
            added++;
            if (added >= 60) break;
          }
        }
      }
    }

    // 5. Bounded high-IDF OR fallback (top 3 rarest query tokens)
    if (andCount < Math.max(limit, 12)) {
      const orTokens = [...tokens]
        .sort((a, b) => (idf.get(b) ?? 1.0) - (idf.get(a) ?? 1.0))
        .slice(0, 3);
      // Score OR candidates quickly by IDF token overlap so we keep the top ~140
      const overlapScores = new Map<number, number>();
      for (const tok of orTokens) {
        const postings = this.store.getPostings(tok);
        if (!postings) continue;
        const w = idf.get(tok) ?? 1.0;
        for (const idx of postings) {
          if (candidates.has(idx)) continue;
          overlapScores.set(idx, (overlapScores.get(idx) ?? 0) + w);
        }
      }
      const topOr = Array.from(overlapScores.entries()).sort((a, b) => b[1] - a[1]);
      let added = 0;
      for (const [idx] of topOr) {
        if (addCandidate(idx, 'or')) added++;
        if (added >= 160) break;
      }
    }

    return candidates;
  }

  private scoreCandidate(
    query: string,
    tokens: string[],
    idf: Map<string, number>,
    rec: IndexedDocRecord,
    visibility: 'visible' | 'not_imported' | 'same_file' | 'unknown',
    usageCount: number,
    intentQuery: string,
    intendedKind?: 'construct' | 'prove',
  ): { score: number; reasons: string[] } {
    const doc = rec.doc;
    const queryFold = normalizeLookup(query);
    const baseFold = normalizeLookup(commandBase(query));
    const kind = doc.kind;
    const namedDefinition = kind === 'notation' || kind === 'definition' || kind === 'recursive-definition';
    const definitional = namedDefinition || kind === 'abbreviation' || kind === 'struct';
    let score = 0;
    const reasons: string[] = [];
    const addReason = (r: string) => {
      if (!reasons.includes(r)) reasons.push(r);
    };

    const isCommand = kind === 'notation' || kind === 'phrase' || kind === 'lexicon';

    if (isCommand && rec.commandFold === queryFold) {
      score += 12000;
      addReason('exact-command');
    }
    if (rec.labelFold && rec.labelFold === queryFold) {
      score += 11000;
      addReason('exact-label');
    }
    if ((kind === 'notation' || kind === 'lexicon') && baseFold && rec.usageKeyFold === baseFold) {
      score += 10000;
      addReason('exact-notation-base');
    }
    if (isCommand && queryFold && rec.commandFold.startsWith(queryFold)) {
      score += 4500 + (600 * queryFold.length) / Math.max(1, rec.commandFold.length);
      addReason('command-prefix');
    }
    if (rec.labelFold && queryFold && rec.labelFold.startsWith(queryFold)) {
      score += 3500 + (400 * queryFold.length) / Math.max(1, rec.labelFold.length);
      addReason('label-prefix');
    }
    if (kind === 'notation') {
      score += 250;
    }

    let construct = CONSTRUCT_INTENT_RE.test(intentQuery);
    let prove = PROVE_INTENT_RE.test(intentQuery);
    if (intendedKind === 'construct') construct = true;
    else if (intendedKind === 'prove') prove = true;

    const qset = new Set(tokens);
    const coreGroups = buildCoreGroups(tokens, 1);
    const qbigrams = new Set<string>();
    for (let i = 0; i < tokens.length - 1; i++) {
      qbigrams.add(bigramKey(tokens[i], tokens[i + 1]));
    }

    if (tokens.length > 0) {
      let queryWeight = 0;
      for (const tok of tokens) queryWeight += idf.get(tok) ?? 1.0;
      if (queryWeight <= 0) queryWeight = 1.0;

      const coverage = (fieldTokens: Iterable<string>): number => {
        const fset = fieldTokens instanceof Set ? fieldTokens : new Set(fieldTokens);
        let hit = 0;
        for (const tok of qset) {
          if (fset.has(tok)) hit += idf.get(tok) ?? 1.0;
        }
        return hit / queryWeight;
      };

      const labelCov = coverage(rec.labelTokens);
      const nameCov = coverage(rec.nameTokens);
      const purposeCov = coverage(rec.purposeTokens);
      const sigCov = coverage(rec.signatureTokens);
      const secCov = coverage(rec.sectionTokens);
      const conceptCov = coverage(rec.unionTokens);

      score +=
        labelCov * 3200 +
        nameCov * 2400 +
        purposeCov * 1800 +
        sigCov * 600 +
        secCov * 600 +
        conceptCov * 500;

      if (conceptCov >= 0.999) {
        score += 1500;
        addReason('all-query-concepts');
      }
      const labelMatched = labelCov >= 0.75;
      if (labelMatched) addReason('label-match');

      if (rec.labelTokens.length > 0 && DOMAIN_ACRONYMS.has(rec.labelTokens[0]) && qset.has(rec.labelTokens[0])) {
        score += 700;
        addReason('domain-acronym');
      }
      if (!labelMatched && nameCov >= 0.75) {
        addReason('name-match');
      }
      if (purposeCov >= 0.999 && tokens.length >= 2) {
        addReason('purpose-match');
      }

      const labelSet = new Set(rec.labelTokens);
      if (
        coreGroups.length > 0 &&
        coreGroups[0].some((tok) => labelSet.has(tok))
      ) {
        let coreBonus = 600;
        if (definitional && (labelCov >= 0.5 || tokens.length <= 4)) {
          coreBonus = 1600;
        }
        score += coreBonus;
      }

      // Demote auxiliary elim/intro/guards helpers unless explicitly queried
      let auxCount = 0;
      for (const tok of labelSet) {
        if (!qset.has(tok) && AUXILIARY_TOKENS.has(tok)) auxCount++;
      }
      if (auxCount > 0) {
        score -= 80 * auxCount;
      }

      // Demote "specialised to X" corollaries when query doesn't mention that namespace
      let nsMentioned = false;
      for (const nt of rec.namespaceTokens) {
        if (qset.has(nt)) {
          nsMentioned = true;
          break;
        }
      }
      if (SPECIALIZED_RE.test(doc.purpose) && !nsMentioned) {
        score -= 800;
      }

      // Demote subdomain-qualified labels (e.g. gaussian_*) when subdomain isn't queried
      let domainQualifiers = 0;
      for (const tok of labelSet) {
        if (!qset.has(tok) && rec.namespaceTokens.has(tok) && !GENERIC_NAMESPACE_TOKENS.has(tok)) {
          domainQualifiers++;
        }
      }
      if (domainQualifiers > 0) {
        score -= 900 * domainQualifiers;
      }

      // Focused label match: every token in label is in the query
      if (!prove && labelSet.size > 0) {
        let subset = true;
        for (const tok of labelSet) {
          if (!qset.has(tok)) {
            subset = false;
            break;
          }
        }
        if (subset) {
          score += 2500;
        }
      }

      // Head-command bonus: query starts with exact constructor label tokens
      if (
        !prove &&
        namedDefinition &&
        rec.labelTokens.length >= 2 &&
        tokens.length >= rec.labelTokens.length
      ) {
        let prefixMatch = true;
        for (let i = 0; i < rec.labelTokens.length; i++) {
          if (tokens[i] !== rec.labelTokens[i]) {
            prefixMatch = false;
            break;
          }
        }
        if (prefixMatch) {
          score += 2500;
        }
      }

      // Adjacent phrase bigram bonuses
      const labelPhrases = computePhraseWeight(qbigrams, rec.labelTokens, idf) / queryWeight;
      const namePhrases = computePhraseWeight(qbigrams, rec.nameTokens, idf) / queryWeight;
      const purposePhrases = computePhraseWeight(qbigrams, rec.purposeTokens, idf) / queryWeight;
      const sectionPhrases = computePhraseWeight(qbigrams, rec.sectionTokens, idf) / queryWeight;
      score +=
        labelPhrases * 1200 +
        namePhrases * 800 +
        purposePhrases * 600 +
        sectionPhrases * 500;

      if (labelPhrases > 0) addReason('label-phrase');
      else if (namePhrases > 0) addReason('name-phrase');
      if (purposePhrases > 0) addReason('purpose-phrase');
      if (sectionPhrases > 0) addReason('section-phrase');
    }

    // Intent priors
    if (construct && !prove) {
      if (CONSTRUCT_KINDS.has(kind)) {
        score += kind === 'notation' ? 1800 : 1100;
        addReason('constructor-intent');
      } else if (PROOF_KINDS.has(kind)) {
        score -= 900;
      }
    }
    if (prove && !construct && PROOF_KINDS.has(kind)) {
      score += kind === 'theorem' ? 1300 : 1200;
      addReason('proof-intent');
    }
    if (!construct && !prove && tokens.length >= 2 && tokens.length <= 5) {
      if (definitional) {
        score += 1200;
        addReason('definitional-intent');
      } else if (PROOF_KINDS.has(kind)) {
        score -= 250;
      }
    }

    // Prefer entries with concrete source paths & gentle logarithmic usage boost
    if (doc.sourcePath && doc.sourcePath !== 'lexicon.tsv') {
      score += 60;
    }
    if (usageCount > 0) {
      score += Math.min(180, Math.log1p(usageCount) * 35);
    }

    // IDE-specific context tie-breaker: gently prefer already-imported visible items
    if (visibility === 'visible') {
      score += 180;
    } else if (visibility === 'same_file') {
      score -= 30;
    }

    return { score, reasons };
  }
}
