import { BUILTIN_SYNONYMS } from './synonyms';
import { DECLARATION_KINDS, PROOF_KINDS, type KindFilterGroup, type SearchCommandKind } from './models';

const GREEK_AND_MATH_CHARS: Record<string, string> = {
  'σ': ' sigma ',
  'Σ': ' sigma ',
  'μ': ' mu ',
  'λ': ' lambda ',
  'φ': ' phi ',
  'π': ' pi ',
  'α': ' alpha ',
  'β': ' beta ',
  'γ': ' gamma ',
  'δ': ' delta ',
  'ε': ' epsilon ',
  'ℝ': ' reals ',
  'ℂ': ' complex ',
  'ℕ': ' natural ',
  'ℤ': ' integer ',
  'ℚ': ' rational ',
};

export const STOPWORDS = new Set([
  'a', 'an', 'and', 'are', 'as', 'at', 'be', 'by', 'can', 'command',
  'construct', 'create', 'current', 'definition', 'do', 'does', 'existing',
  'find', 'for', 'from', 'give', 'how', 'i', 'in', 'is', 'it', 'library',
  'make', 'me', 'need', 'of', 'on', 'operator', 'or', 'original', 'please',
  'prove', 'show', 'some', 'term', 'that', 'the', 'theorem', 'there', 'to',
  'tool', 'up', 'use', 'using', 'we', 'what', 'where', 'with',
]);

const TOKEN_CANON: Record<string, string> = {
  prod: 'product',
  products: 'product',
  mul: 'product',
  multiplication: 'product',
  multiplicative: 'product',
  multiplied: 'product',
  multiply: 'product',
  multiplies: 'product',
  multiplying: 'product',
  sums: 'sum',
  naturals: 'natural',
  numbers: 'number',
  valuations: 'valuation',
  primes: 'prime',
  sets: 'set',
  map: 'function',
  maps: 'function',
  mapping: 'function',
  mappings: 'function',
  functions: 'function',
  attains: 'attain',
  compactness: 'compact',
  max: 'maximum',
  maxima: 'maximum',
  min: 'minimum',
  minima: 'minimum',
};

const STEM_EXCEPTIONS = new Set([
  'analysis', 'basis', 'being', 'bring', 'class', 'during', 'everything',
  'king', 'mathematics', 'nothing', 'physics', 'ring', 'series', 'sing',
  'something', 'species', 'spring', 'string', 'thing', 'wing',
]);

const ASCII_ALPHA_RE = /^[a-z]+$/;
const LATIN_TOKEN_RE = /^[a-z][a-z0-9]+$/;
const HAN_TOKEN_RE = /^[\u4e00-\u9fff]+$/;
const CANDIDATE_RE = /[a-z][a-z0-9]+|[\u4e00-\u9fff]+/g;

export function stemWord(raw: string): string {
  let word = raw;
  if (STEM_EXCEPTIONS.has(word) || word.length <= 3 || !ASCII_ALPHA_RE.test(word)) {
    return word;
  }
  if (word.endsWith('ibility') && word.length > 8) {
    word = `${word.slice(0, -6)}ible`;
  } else if (word.endsWith('ivity') && word.length > 7) {
    word = `${word.slice(0, -5)}ive`;
  } else if (word.endsWith('ies') && word.length > 4) {
    word = `${word.slice(0, -3)}y`;
  } else if (
    word.endsWith('sses') ||
    word.endsWith('xes') ||
    word.endsWith('ches') ||
    word.endsWith('shes') ||
    word.endsWith('zes')
  ) {
    word = word.slice(0, -2);
  } else if (
    word.endsWith('s') &&
    !word.endsWith('ss') &&
    !word.endsWith('us') &&
    !word.endsWith('is')
  ) {
    word = word.slice(0, -1);
  }
  if (word.endsWith('ly') && word.length > 4) {
    word = word.slice(0, -2);
  }
  if (word.endsWith('ied') && word.length > 4) {
    word = `${word.slice(0, -3)}y`;
  } else if (word.endsWith('ed') && word.length > 4 && !word.endsWith('eed')) {
    word = word.slice(0, -2);
  } else if (
    word.endsWith('ing') &&
    word.length > 5 &&
    !word.endsWith('ring') &&
    !word.endsWith('thing') &&
    !word.endsWith('king') &&
    !word.endsWith('wing') &&
    !word.endsWith('sing') &&
    !word.endsWith('being')
  ) {
    word = word.slice(0, -3);
    if (
      word.length > 2 &&
      word[word.length - 1] === word[word.length - 2] &&
      !'lsz'.includes(word[word.length - 1])
    ) {
      word = word.slice(0, -1);
    }
  }
  if (word.endsWith('e') && word.length > 5 && !word.endsWith('ee')) {
    word = word.slice(0, -1);
  }
  return word;
}

const tokenNormCache = new Map<string, string>();

export function normalizeToken(word: string): string {
  const cached = tokenNormCache.get(word);
  if (cached !== undefined) {
    return cached;
  }
  const canon = TOKEN_CANON[word] ?? word;
  const stemmed = stemWord(canon);
  if (tokenNormCache.size > 65536) {
    tokenNormCache.clear();
  }
  tokenNormCache.set(word, stemmed);
  return stemmed;
}

export function compactText(text: string, limit?: number): string {
  const value = text.trim().replace(/\s+/g, ' ');
  if (limit !== undefined && value.length > limit) {
    return `${value.slice(0, Math.max(1, limit - 1)).trimEnd()}…`;
  }
  return value;
}

export function camelToSnake(value: string): string {
  const stripped = value.replace(/^\\+/, '');
  return stripped
    .replace(/([A-Z]+)([A-Z][a-z])/g, '$1_$2')
    .replace(/([a-z0-9])([A-Z])/g, '$1_$2')
    .toLowerCase();
}

export function identifierWords(value: string): string {
  return camelToSnake(value).replace(/[_\\-]+/g, ' ').trim();
}

export function commandBase(command: string): string {
  const m = command.match(/\\[A-Za-z][A-Za-z0-9]*/);
  return m ? m[0] : command.trim();
}

export function commandArity(command: string): number | undefined {
  const base = commandBase(command);
  if (!base.startsWith('\\')) {
    return undefined;
  }
  const braceMatches = command.match(/\{[^{}]*\}/g);
  if (braceMatches && braceMatches.length > 0) {
    return braceMatches.length;
  }
  const bracketMatches = command.match(/\[[^\[\]]*\]/g);
  if (bracketMatches && bracketMatches.length > 0) {
    return bracketMatches.length;
  }
  return 0;
}

export function extractCommandArgs(command: string): { argNames: string[]; bracketArgs: boolean } {
  const base = commandBase(command);
  if (!base.startsWith('\\')) {
    return { argNames: [], bracketArgs: false };
  }
  const afterBase = command.slice(command.indexOf(base) + base.length);
  const braceArgs: string[] = [];
  const braceRe = /\{([^{}]*)\}/g;
  let m: RegExpExecArray | null;
  while ((m = braceRe.exec(afterBase)) !== null) {
    braceArgs.push(m[1].trim() || `arg${braceArgs.length + 1}`);
  }
  if (braceArgs.length > 0) {
    return { argNames: braceArgs, bracketArgs: false };
  }
  const bracketArgs: string[] = [];
  const bracketRe = /\[([^\[\]]*)\]/g;
  while ((m = bracketRe.exec(afterBase)) !== null) {
    bracketArgs.push(m[1].trim() || `arg${bracketArgs.length + 1}`);
  }
  if (bracketArgs.length > 0) {
    return { argNames: bracketArgs, bracketArgs: true };
  }
  return { argNames: [], bracketArgs: false };
}

export function normalizeLookup(value: string): string {
  return compactText(value).toLowerCase();
}

export class Terminology {
  private readonly synonyms: Map<string, string[]>;
  private readonly phrases: string[];

  constructor(extra?: Record<string, string[]>) {
    this.synonyms = new Map<string, string[]>();
    for (const [k, v] of Object.entries(BUILTIN_SYNONYMS)) {
      this.synonyms.set(k, [...v]);
    }
    if (extra) {
      for (const [k, v] of Object.entries(extra)) {
        if (!Array.isArray(v)) continue;
        const cleaned = v.filter((s): s is string => typeof s === 'string' && s.trim().length > 0);
        if (cleaned.length === 0) continue;
        const merged = Array.from(new Set([...(this.synonyms.get(k) ?? []), ...cleaned]));
        this.synonyms.set(k, merged);
      }
    }
    this.phrases = Array.from(this.synonyms.keys()).sort((a, b) => b.length - a.length);
  }

  public expand(query: string): string {
    let value = query;
    for (const phrase of this.phrases) {
      if (value.includes(phrase)) {
        const replacement = this.synonyms.get(phrase)!.join(' ');
        value = value.split(phrase).join(` ${replacement} `);
      }
    }
    return value;
  }
}

export const DEFAULT_TERMINOLOGY = new Terminology();

export function normalizeMathText(text: string): string {
  // Fast check for non-ASCII characters
  let value = text;
  let hasNonAscii = false;
  for (let i = 0; i < value.length; i++) {
    if (value.charCodeAt(i) > 127) {
      hasNonAscii = true;
      break;
    }
  }
  if (hasNonAscii) {
    value = value.normalize('NFKC');
    for (const [sym, repl] of Object.entries(GREEK_AND_MATH_CHARS)) {
      if (value.includes(sym)) {
        value = value.split(sym).join(repl);
      }
    }
  }
  if (value.includes('\\')) {
    value = value.replace(/\\[A-Za-z][A-Za-z0-9]*/g, (m) => ` ${identifierWords(m)} `);
  }
  if (/[a-z0-9][A-Z]/.test(value)) {
    value = value.replace(/\b[A-Za-z][A-Za-z0-9]*[A-Z][A-Za-z0-9]*\b/g, (m) => ` ${identifierWords(m)} `);
  }
  if (value.includes('_')) {
    value = value.replace(/_/g, ' ');
  }
  return value;
}

export function tokenize(
  text: string,
  terminology: Terminology = DEFAULT_TERMINOLOGY,
  options: { dropStopwords?: boolean; expandSynonyms?: boolean } = {},
): string[] {
  const dropStopwords = options.dropStopwords ?? true;
  const expandSynonyms = options.expandSynonyms ?? true;
  const expanded = expandSynonyms ? terminology.expand(text) : text;
  const normalized = normalizeMathText(expanded).toLowerCase();
  const candidates = normalized.match(CANDIDATE_RE);
  if (!candidates || candidates.length === 0) {
    return [];
  }

  let hasLatin = false;
  for (const c of candidates) {
    if (LATIN_TOKEN_RE.test(c) && (!dropStopwords || !STOPWORDS.has(c))) {
      hasLatin = true;
      break;
    }
  }

  const out: string[] = [];
  const seen = new Set<string>();
  const push = (tok: string) => {
    if (!seen.has(tok)) {
      seen.add(tok);
      out.push(tok);
    }
  };

  for (const candidate of candidates) {
    if (HAN_TOKEN_RE.test(candidate)) {
      if (hasLatin || candidate.length === 1) {
        continue;
      }
      if (candidate.length <= 8) {
        push(candidate);
      }
      if (candidate.length > 2) {
        for (let i = 0; i < candidate.length - 1; i++) {
          push(candidate.slice(i, i + 2));
        }
      }
    } else if (!dropStopwords || !STOPWORDS.has(candidate)) {
      push(normalizeToken(candidate));
    }
  }
  return out;
}

export interface ParsedInlineQuery {
  query: string;
  kindGroup?: KindFilterGroup;
  namespace?: string;
  importedOnly?: boolean;
}

// Named environments are aliases for their existing sidebar group.
const INLINE_FILTER_RE = new RegExp(
  '^(?:(op|notation|cmd|command|def|thm|imported|structure-item|' + DECLARATION_KINDS.join('|') + '):' +
    '|kind:(notation|op|def|thm|all)\\b|@([A-Za-z0-9_/-]+)\\b|ns:([A-Za-z0-9_/-]+)\\b)\\s*',
  'i',
);

/**
 * Parse optional human-friendly inline search prefixes:
 *   `op: ...` / `notation: ...` / `kind:notation ...`
 *   `def: ...` / `kind:def ...`
 *   `thm: ...` / `lemma: ...` / `kind:thm ...`
 *   `@measure ...` / `ns:algebra/ring ...`
 *   `imported: ...`
 */
export function parseInlineQueryFilters(raw: string): ParsedInlineQuery {
  let rest = raw.trim();
  let kindGroup: KindFilterGroup | undefined;
  let namespace: string | undefined;
  let importedOnly: boolean | undefined;

  // Iteratively peel recognized leading filter tokens
  for (let iter = 0; iter < 4; iter++) {
    const m = rest.match(INLINE_FILTER_RE);
    if (!m) break;
    const shortPrefix = m[1]?.toLowerCase();
    const kindVal = m[2]?.toLowerCase();
    const atNs = m[3];
    const explicitNs = m[4];

    if (shortPrefix) {
      if (shortPrefix === 'op' || shortPrefix === 'notation' || shortPrefix === 'cmd' || shortPrefix === 'command') {
        kindGroup = 'notation';
      } else if (shortPrefix === 'imported') {
        importedOnly = true;
      } else {
        kindGroup = shortPrefix === 'thm' || PROOF_KINDS.has(shortPrefix as SearchCommandKind) ? 'thm' : 'def';
      }
    } else if (kindVal) {
      if (kindVal === 'op' || kindVal === 'notation') kindGroup = 'notation';
      else if (kindVal === 'def') kindGroup = 'def';
      else if (kindVal === 'thm') kindGroup = 'thm';
      else kindGroup = 'all';
    } else if (atNs) {
      namespace = atNs.replace(/^\/+|\/+$/g, '');
    } else if (explicitNs) {
      namespace = explicitNs.replace(/^\/+|\/+$/g, '');
    }
    rest = rest.slice(m[0].length);
  }

  return {
    query: rest.trim(),
    kindGroup,
    namespace,
    importedOnly,
  };
}
