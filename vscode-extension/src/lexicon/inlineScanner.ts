import type { LexiconEntry, RenderLexicon } from './lexiconLoader';
import { BUILTIN_TEX_SYMBOLS, compileLexiconInlineSymbol, type InlineSymbolSpec } from './mathmlToUnicode';

export interface ConcealableToken {
  line: number;
  startChar: number;
  endChar: number;
  command: string;
  marker: string;
  rawText: string;
  display: string;
  lexiconEntry?: LexiconEntry;
}

export interface CursorSelectionLike {
  startLine: number;
  startChar: number;
  endLine: number;
  endChar: number;
}

const SKIP_TEX_COMMANDS = new Set([
  'begin',
  'end',
  'label',
  'import',
  'obv',
  'auto',
  'ref',
  'hyperref',
  'section',
  'subsection',
  'subsubsection',
  'paragraph',
  'chapter',
  'title',
  'item',
  'textit',
  'textbf',
  'emph',
  'text',
  'mathrm',
  'mathbf',
  'mathbb',
  'mathcal',
  'mathfrak',
  'mathsf',
  'operatorname',
  'left',
  'right',
  'big',
  'Big',
  'bigg',
  'Bigg',
  'quad',
  'qquad',
  'hspace',
  'vspace',
  'newline',
  'displaystyle',
  'textstyle',
  'limits',
  'nolimits',
  'structure',
  'reduct',
  'newcommand',
  'renewcommand',
  'DeclareMathOperator',
]);

const MATH_ENVS = new Set(['align', 'align*', 'equation', 'equation*', 'gather', 'gather*', 'multline', 'multline*']);

export interface InlineScanOptions {
  lexicon?: RenderLexicon;
  startLine?: number;
  endLine?: number;
  compactSimpleSubscripts?: boolean;
}

export class InlineSymbolResolver {
  private readonly cache = new Map<string, InlineSymbolSpec | null>();

  constructor(private readonly lexicon?: RenderLexicon) {}

  public resolve(
    marker: string,
    bracketArg?: string,
    compactSimpleSubscripts = true,
  ): { display: string; entry?: LexiconEntry; consumesBracket: boolean } | undefined {
    const lexEntry = this.lexicon?.lookupBestMathEntry(marker, bracketArg !== undefined ? 1 : undefined);
    if (lexEntry) {
      const cacheKey = `${lexEntry.category}\x00${lexEntry.marker}\x00${lexEntry.arity}`;
      let spec = this.cache.get(cacheKey);
      if (spec === undefined) {
        spec = compileLexiconInlineSymbol(lexEntry) ?? null;
        this.cache.set(cacheKey, spec);
      }
      if (spec) {
        if (bracketArg !== undefined && compactSimpleSubscripts && spec.renderBracket) {
          const compact = spec.renderBracket(bracketArg);
          if (compact) {
            return { display: compact, entry: lexEntry, consumesBracket: true };
          }
        }
        return { display: spec.headDisplay, entry: lexEntry, consumesBracket: false };
      }
    }
    const builtin = BUILTIN_TEX_SYMBOLS[marker];
    if (builtin) {
      return { display: builtin, consumesBracket: false };
    }
    return undefined;
  }
}

/**
 * Scan a Felix `.tex` source document and return all concealable math-mode TeX command
 * spans within `[startLine, endLine]` (0-based inclusive). Tracks `$ ... $`, `$$ ... $$`,
 * `\[ ... \]`, math environments (`align*`, etc.), and `%` comments from line 0 so math
 * mode state is always exact even when only scanning the visible editor viewport.
 */
export function scanConcealableTokens(
  text: string,
  options: InlineScanOptions = {},
): ConcealableToken[] {
  const lines = text.split(/\r?\n/);
  const minLine = Math.max(0, options.startLine ?? 0);
  const maxLine = Math.min(lines.length - 1, options.endLine ?? lines.length - 1);
  const compactBrackets = options.compactSimpleSubscripts ?? true;
  const resolver = new InlineSymbolResolver(options.lexicon);

  const tokens: ConcealableToken[] = [];
  let mathMode: 'none' | 'dollar' | 'ddollar' | 'bracket' | 'env' = 'none';
  let activeMathEnv = '';

  for (let lineIdx = 0; lineIdx <= maxLine; lineIdx++) {
    const line = lines[lineIdx];
    const inRange = lineIdx >= minLine;
    let i = 0;

    while (i < line.length) {
      const ch = line[i];

      // Line comment `%` (not preceded by unescaped `\`)
      if (ch === '%') {
        break;
      }

      // Handle math delimiters
      if (ch === '$') {
        if (line[i + 1] === '$') {
          if (mathMode === 'none') mathMode = 'ddollar';
          else if (mathMode === 'ddollar') mathMode = 'none';
          i += 2;
          continue;
        }
        if (mathMode === 'none') mathMode = 'dollar';
        else if (mathMode === 'dollar') mathMode = 'none';
        i += 1;
        continue;
      }

      if (ch === '\\') {
        // Escaped non-alpha symbol like `\%`, `\$`, `\{`, `\[`, `\]`
        const next = line[i + 1];
        if (!next) {
          i += 1;
          continue;
        }
        if (next === '[') {
          if (mathMode === 'none') mathMode = 'bracket';
          i += 2;
          continue;
        }
        if (next === ']') {
          if (mathMode === 'bracket') mathMode = 'none';
          i += 2;
          continue;
        }
        if (!/[A-Za-z]/.test(next)) {
          i += 2;
          continue;
        }

        // Read command name `\[A-Za-z_]+` (Felix allows underscores in custom commands too, e.g. `\ring_add`)
        let end = i + 1;
        while (end < line.length && /[A-Za-z0-9_]/.test(line[end])) {
          end += 1;
        }
        const marker = line.slice(i + 1, end);

        // Track `\begin{align*}` / `\end{align*}`
        if (marker === 'begin' || marker === 'end') {
          const envMatch = /^\{([^}]+)\}/.exec(line.slice(end));
          if (envMatch) {
            const envName = envMatch[1];
            if (MATH_ENVS.has(envName)) {
              if (marker === 'begin' && mathMode === 'none') {
                mathMode = 'env';
                activeMathEnv = envName;
              } else if (marker === 'end' && mathMode === 'env' && activeMathEnv === envName) {
                mathMode = 'none';
                activeMathEnv = '';
              }
            }
            i = end + envMatch[0].length;
            continue;
          }
        }

        if (mathMode !== 'none' && inRange && !SKIP_TEX_COMMANDS.has(marker)) {
          // Special case: `\not\in` -> `∉`
          if (marker === 'not' && line.slice(end).startsWith('\\in') && !/[A-Za-z0-9_]/.test(line[end + 3] ?? '')) {
            tokens.push({
              line: lineIdx,
              startChar: i,
              endChar: end + 3,
              command: '\\not\\in',
              marker: 'notin',
              rawText: line.slice(i, end + 3),
              display: '∉',
              lexiconEntry: options.lexicon?.lookup('relation', 'notelem', 0),
            });
            i = end + 3;
            continue;
          }

          // Optional simple `[arg]` bracket right after command (for Felix `structop`s like `\groupInv[G]`)
          let bracketArg: string | undefined;
          let bracketEnd = end;
          if (line[end] === '[') {
            const closeIdx = line.indexOf(']', end + 1);
            if (closeIdx > end + 1) {
              const inner = line.slice(end + 1, closeIdx);
              if (!inner.includes('[') && !inner.includes('\\') && !inner.includes('$')) {
                bracketArg = inner.trim();
                bracketEnd = closeIdx + 1;
              }
            }
          }

          const resolved = resolver.resolve(marker, bracketArg, compactBrackets);
          if (resolved) {
            const tokenEnd = resolved.consumesBracket ? bracketEnd : end;
            tokens.push({
              line: lineIdx,
              startChar: i,
              endChar: tokenEnd,
              command: `\\${marker}`,
              marker,
              rawText: line.slice(i, tokenEnd),
              display: resolved.display,
              lexiconEntry: resolved.entry,
            });
            i = tokenEnd;
            continue;
          }
        }

        i = end;
        continue;
      }

      i += 1;
    }
  }

  return tokens;
}

/**
 * Filter tokens that should stay concealed given current editor cursor(s)/selection(s).
 * Any token touched by a cursor or selection is EXCLUDED so the underlying TeX command
 * is immediately revealed for direct editing.
 */
export function filterConcealedTokens(
  tokens: ConcealableToken[],
  selections: CursorSelectionLike[],
  revealMode: 'token' | 'line' = 'token',
): ConcealableToken[] {
  if (selections.length === 0) {
    return tokens;
  }
  return tokens.filter((tok) => {
    for (const sel of selections) {
      if (revealMode === 'line') {
        if (tok.line >= sel.startLine && tok.line <= sel.endLine) {
          return false;
        }
        continue;
      }
      // 'token' mode: reveal if selection intersects or touches [startChar, endChar] on tok.line
      if (tok.line < sel.startLine || tok.line > sel.endLine) {
        continue;
      }
      const selStart = tok.line === sel.startLine ? sel.startChar : 0;
      const selEnd = tok.line === sel.endLine ? sel.endChar : Number.MAX_SAFE_INTEGER;
      if (selStart <= tok.endChar && selEnd >= tok.startChar) {
        return false;
      }
    }
    return true;
  });
}
