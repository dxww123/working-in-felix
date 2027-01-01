import fs from 'node:fs';

export type TemplatePiece =
  | { kind: 'lit'; text: string }
  | { kind: 'slot'; index: number };

export interface LexiconEntry {
  category: string;
  marker: string;
  arity: number;
  template: string;
  pieces: TemplatePiece[];
  usedSlots: boolean[];
  lineNumber: number;
  module?: string;
}

export interface SourceTemplate {
  module: string;
  cat: string;
  m: string;
  arity: number;
  template: string;
  command?: string;
  infix?: string;
  indexed?: string;
}

// Doc IR is external data. Accept only tags and attributes produced by
// the @render compiler. Slots are validated separately against the arity.
function isSourceMathml(markup: string): boolean {
  if (!markup || markup.length > 65536) return false;
  const stack: string[] = [];
  const tags = /<([^<>]*)>/g;
  let pos = 0;
  for (const m of markup.matchAll(tags)) {
    if (markup.slice(pos, m.index).includes('<')) return false;
    pos = m.index! + m[0].length;
    const tag = m[1];
    if (/^x[1-9][0-9]*\/$/.test(tag)) continue;
    if (/^mspace width="(?:[01](?:\.[0-9]{1,4})?|2)em"\/$/.test(tag)) continue;
    if (tag.startsWith('/')) {
      if (stack.pop() !== tag.slice(1)) return false;
      continue;
    }
    if (!/^(?:mrow|mi|mn|mo|mtext|msub|msup|msubsup|msqrt|mfrac|mover|munder|mtable|mtr|mtd)(?: (?:stretchy="(?:true|false)"|mathvariant="normal"|accent="true"|linethickness="0"|[lr]space="0\.\d{1,4}em"))*$/.test(tag)) return false;
    stack.push(tag.split(' ', 1)[0]);
  }
  return pos > 0 && !stack.length && !markup.slice(pos).includes('<');
}

const SUPPORTED_CATEGORIES = new Set([
  'operator',
  'relation',
  'relation_neg',
  'predicate',
  'predicate_neg',
  'structop',
  'const',
  'verb',
  'verb_neg',
  'verb_plural',
  'adj',
  'adj_neg',
  'adj_plural',
  'noun',
  'noun_neg',
  'noun_plural',
  'phrase',
  'phrase_neg',
]);

const SLOT_RE = /<x([1-9][0-9]*)\s*\/>/g;

export function parseLexiconTemplate(
  template: string,
  arity: number,
): { pieces: TemplatePiece[]; usedSlots: boolean[] } | undefined {
  if (!Number.isSafeInteger(arity) || arity < 0 || arity > 1024) return undefined;
  const pieces: TemplatePiece[] = [];
  const usedSlots = new Array<boolean>(arity).fill(false);
  let lastIndex = 0;

  SLOT_RE.lastIndex = 0;
  let m: RegExpExecArray | null;
  while ((m = SLOT_RE.exec(template)) !== null) {
    const slotNum = Number.parseInt(m[1], 10);
    if (slotNum < 1 || slotNum > arity) {
      return undefined;
    }
    if (m.index > lastIndex) {
      pieces.push({ kind: 'lit', text: template.slice(lastIndex, m.index) });
    }
    const idx = slotNum - 1;
    pieces.push({ kind: 'slot', index: idx });
    usedSlots[idx] = true;
    lastIndex = m.index + m[0].length;
  }
  if (lastIndex < template.length) {
    pieces.push({ kind: 'lit', text: template.slice(lastIndex) });
  }
  return { pieces, usedSlots };
}

export function renderLexiconEntry(entry: LexiconEntry, args: string[]): string | undefined {
  let out = '';
  for (const piece of entry.pieces) {
    if (piece.kind === 'lit') {
      out += piece.text;
    } else {
      out += args[piece.index] ?? '';
    }
    if (out.length > 256 * 1024) return undefined;
  }
  return out;
}

export function entryUsesAllSlots(entry: LexiconEntry, arity: number): boolean {
  return entry.arity === arity && entry.usedSlots.every(Boolean);
}

export class RenderLexicon {
  private readonly byKey = new Map<string, LexiconEntry>();
  private readonly byMarker = new Map<string, LexiconEntry[]>();
  public readonly sourcePath?: string;
  private sourceTemplates?: Map<string, LexiconEntry>;
  private readonly commands = new Map<string, Map<number, LexiconEntry | null>>();
  private readonly indexed = new Map<string, LexiconEntry | null>();
  private readonly infixes = new Map<string, LexiconEntry | null>();

  constructor(entries: LexiconEntry[] = [], sourcePath?: string) {
    this.sourcePath = sourcePath;
    for (const e of entries) {
      const key = `${e.category}\x00${e.marker}\x00${e.arity}`;
      this.byKey.set(key, e);
      const list = this.byMarker.get(e.marker);
      if (list) {
        list.push(e);
      } else {
        this.byMarker.set(e.marker, [e]);
      }
    }
  }

  public get size(): number {
    return this.byKey.size;
  }

  public entries(): IterableIterator<LexiconEntry> {
    return this.byKey.values();
  }

  public static parse(content: string, sourcePath?: string): RenderLexicon {
    const entries: LexiconEntry[] = [];
    let module: string | undefined;
    const lines = content.split(/\r?\n/);
    for (let i = 0; i < lines.length; i++) {
      const rawLine = lines[i];
      const trimmed = rawLine.trim();
      if (trimmed.startsWith('# @module ')) module = trimmed.slice('# @module '.length);
      if (trimmed === '# @global') module = undefined;
      if (trimmed.length === 0 || trimmed.startsWith('#')) {
        continue;
      }
      const cols = rawLine.split('\t');
      if (cols.length < 4) {
        continue;
      }
      const category = cols[0].trim();
      const marker = cols[1].trim();
      const arityStr = cols[2].trim();
      const template = cols.slice(3).join('\t').trim();
      if (!SUPPORTED_CATEGORIES.has(category) || marker.length === 0 || template.length === 0) {
        continue;
      }
      const arity = Number.parseInt(arityStr, 10);
      if (!Number.isFinite(arity) || arity < 0 || String(arity) !== arityStr) {
        continue;
      }
      const parsed = parseLexiconTemplate(template, arity);
      if (!parsed) {
        continue;
      }
      entries.push({
        category,
        marker,
        arity,
        template,
        pieces: parsed.pieces,
        usedSlots: parsed.usedSlots,
        lineNumber: i + 1,
        ...(module && { module }),
      });
    }
    return new RenderLexicon(entries, sourcePath);
  }

  public static loadFile(filePath: string): RenderLexicon {
    const content = fs.readFileSync(filePath, 'utf8');
    return RenderLexicon.parse(content, filePath);
  }

  /**
   * Exact `(category, marker, arity)` lookup matching `docgen/src/lexicon.rs`.
   */
  public lookup(category: string, marker: string, arity: number): LexiconEntry | undefined {
    const direct = this.byKey.get(`${category}\x00${marker}\x00${arity}`);
    if (direct) {
      return direct;
    }
    if (arity === 0 && (category === 'adj' || category === 'noun')) {
      return this.byKey.get(`phrase\x00${marker}\x000`);
    }
    return undefined;
  }

  /** Build a self-contained preview without copying stale workspace entries. */
  public withSourceTemplates(rules: SourceTemplate[]): RenderLexicon {
    const overlay = new RenderLexicon();
    overlay.sourceTemplates = new Map();
    for (const rule of rules) {
      if (!rule || typeof rule !== 'object') continue;
      const {module, cat, m, arity, template, command, infix, indexed} = rule;
      if (typeof module !== 'string' || !module || typeof m !== 'string' || !m ||
          !['const', 'operator', 'structop', 'predicate', 'predicate_neg', 'relation', 'relation_neg'].includes(cat) ||
          typeof template !== 'string' || !isSourceMathml(template)) continue;
      const parsed = parseLexiconTemplate(template, arity);
      if (!parsed) continue;
      const entry = {module, category: cat, marker: m, arity, template, ...parsed, lineNumber: 0};
      overlay.sourceTemplates.set([module, cat, m, arity].join('\x00'), entry);
      if (infix !== undefined || indexed !== undefined) {
        const name = infix ?? indexed;
        if (command !== undefined || (infix !== undefined && indexed !== undefined) ||
            cat !== 'operator' || typeof name !== 'string' || !/^[A-Za-z]+$/.test(name) ||
            (infix !== undefined ? arity !== 2 : arity < 1 || arity > 3)) continue;
        const table = infix !== undefined ? overlay.infixes : overlay.indexed;
        const prev = table.get(name);
        const unique = prev === undefined || (prev && prev.module === module &&
          prev.marker === m && prev.arity === arity);
        table.set(name, unique ? entry : null);
        continue;
      }
      if (typeof command !== 'string' || !/^[A-Za-z]+$/.test(command) || cat.endsWith('_neg')) continue;
      const byArity = overlay.commands.get(command) ?? new Map<number, LexiconEntry | null>();
      // In untyped prose we only know the spelling and argument count.
      // Ambiguous names must never inherit whichever template came last.
      const prev = byArity.get(arity);
      const unique = prev === undefined || (prev && prev.module === module && prev.marker === m && prev.category === cat);
      byArity.set(arity, unique ? entry : null);
      overlay.commands.set(command, byArity);
    }
    return overlay;
  }

  /** The verifier includes exactly the active import closure in a preview. */
  public proseCommand(name: string): ReadonlyMap<number, LexiconEntry | null> | undefined {
    return this.commands.get(name);
  }

  public proseIndexed(name: string): LexiconEntry | undefined {
    return this.indexed.get(name) ?? undefined;
  }

  public proseInfix(name: string): LexiconEntry | undefined {
    return this.infixes.get(name) ?? undefined;
  }

  /** Match the declaration in Doc IR, including exports rooted above library/. */
  public lookupFor(category: string, marker: string, arity: number, ref?: string): LexiconEntry | undefined {
    const owner = ref?.split('#', 2);
    // A source snapshot is complete, including an empty array. Old
    // catalog rows must not reconstruct removed or invalid templates.
    if (this.sourceTemplates) {
      return owner?.length === 2
        ? this.sourceTemplates.get([owner[0], category, marker, arity].join('\x00'))
        : undefined;
    }
    const entry = this.lookup(category, marker, arity);
    if (!entry?.module) return entry;
    if (owner?.length === 2 && (owner[0] === entry.module || owner[0] === 'library/' + entry.module)) {
      return entry;
    }
    return undefined;
  }

  /**
   * Lookup all lexicon entries sharing a TeX command marker (for inline concealment & hover).
   */
  public lookupByMarker(marker: string): LexiconEntry[] {
    return this.byMarker.get(marker) ?? [];
  }

  /**
   * Choose the best math-mode lexicon entry for a TeX command marker.
   */
  public lookupBestMathEntry(marker: string, preferBracketArity?: number): LexiconEntry | undefined {
    const list = this.byMarker.get(marker);
    if (!list || list.length === 0) {
      return undefined;
    }
    if (preferBracketArity !== undefined) {
      const structMatch = list.find(
        (e) => e.category === 'structop' && e.arity === preferBracketArity,
      );
      if (structMatch) {
        return structMatch;
      }
    }
    const mathPriority = ['relation', 'operator', 'structop', 'const', 'predicate', 'phrase'];
    for (const cat of mathPriority) {
      const zero = list.find((e) => e.category === cat && e.arity === 0);
      if (zero) return zero;
      const any = list.find((e) => e.category === cat);
      if (any) return any;
    }
    return list[0];
  }
}
