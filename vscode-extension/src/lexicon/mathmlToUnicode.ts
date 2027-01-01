import type { LexiconEntry } from './lexiconLoader';

/**
 * Built-in LaTeX / Felix math commands mapped to clean Unicode symbols.
 */
export const BUILTIN_TEX_SYMBOLS: Record<string, string> = {
  // Logic & quantifiers
  forall: '∀',
  exists: '∃',
  neg: '¬',
  lnot: '¬',
  land: '∧',
  wedge: '∧',
  lor: '∨',
  vee: '∨',
  top: '⊤',
  bot: '⊥',
  vdash: '⊢',
  models: '⊨',
  implies: '⇒',
  Rightarrow: '⇒',
  Leftarrow: '⇐',
  iff: '⇔',
  Leftrightarrow: '⇔',
  to: '→',
  rightarrow: '→',
  leftarrow: '←',
  leftrightarrow: '↔',
  mapsto: '↦',
  hookrightarrow: '↪',
  twoheadrightarrow: '↠',

  // Set theory & relations
  in: '∈',
  notin: '∉',
  ni: '∋',
  emptyset: '∅',
  varnothing: '∅',
  subseteq: '⊆',
  subset: '⊂',
  supseteq: '⊇',
  supset: '⊃',
  cup: '∪',
  cap: '∩',
  bigcup: '⋃',
  bigcap: '⋂',
  setminus: '∖',
  times: '×',
  otimes: '⊗',
  oplus: '⊕',
  odot: '⊙',
  circ: '∘',
  cdot: '·',
  cdots: '⋯',
  ldots: '…',
  dots: '…',
  neq: '≠',
  ne: '≠',
  leq: '≤',
  le: '≤',
  geq: '≥',
  ge: '≥',
  prec: '≺',
  preceq: '≼',
  succ: '≻',
  succeq: '≽',
  equiv: '≡',
  approx: '≈',
  sim: '∼',
  simeq: '≃',
  cong: '≅',
  propto: '∝',
  perp: '⊥',
  parallel: '∥',
  mid: '∣',
  nmid: '∤',
  pm: '±',
  mp: '∓',
  infty: '∞',
  partial: '∂',
  nabla: '∇',
  sum: '∑',
  prod: '∏',
  coprod: '∐',
  int: '∫',
  oint: '∮',
  langle: '⟨',
  rangle: '⟩',
  lfloor: '⌊',
  rfloor: '⌋',
  lceil: '⌈',
  rceil: '⌉',
  Vert: '‖',
  vert: '|',
  star: '⋆',
  ast: '∗',
  dagger: '†',
  bullet: '•',
  square: '□',
  diamond: '⋄',
  triangle: '△',

  // Blackboard bold shortcuts sometimes used in Felix
  mathbbN: 'ℕ',
  mathbbZ: 'ℤ',
  mathbbQ: 'ℚ',
  mathbbR: 'ℝ',
  mathbbC: 'ℂ',

  // Greek lowercase
  alpha: 'α',
  beta: 'β',
  gamma: 'γ',
  delta: 'δ',
  epsilon: 'ϵ',
  varepsilon: 'ε',
  zeta: 'ζ',
  eta: 'η',
  theta: 'θ',
  vartheta: 'ϑ',
  iota: 'ι',
  kappa: 'κ',
  lambda: 'λ',
  mu: 'μ',
  nu: 'ν',
  xi: 'ξ',
  pi: 'π',
  varpi: 'ϖ',
  rho: 'ρ',
  varrho: 'ϱ',
  sigma: 'σ',
  varsigma: 'ς',
  tau: 'τ',
  upsilon: 'υ',
  phi: 'ϕ',
  varphi: 'φ',
  chi: 'χ',
  psi: 'ψ',
  omega: 'ω',

  // Greek uppercase
  Gamma: 'Γ',
  Delta: 'Δ',
  Theta: 'Θ',
  Lambda: 'Λ',
  Xi: 'Ξ',
  Pi: 'Π',
  Sigma: 'Σ',
  Upsilon: 'Υ',
  Phi: 'Φ',
  Psi: 'Ψ',
  Omega: 'Ω',
};

const SUBSCRIPT_MAP: Record<string, string> = {
  '0': '₀',
  '1': '₁',
  '2': '₂',
  '3': '₃',
  '4': '₄',
  '5': '₅',
  '6': '₆',
  '7': '₇',
  '8': '₈',
  '9': '₉',
  '+': '₊',
  '-': '₋',
  '−': '₋',
  '=': '₌',
  '(': '₍',
  ')': '₎',
  a: 'ₐ',
  e: 'ₑ',
  h: 'ₕ',
  i: 'ᵢ',
  j: 'ⱼ',
  k: 'ₖ',
  l: 'ₗ',
  m: 'ₘ',
  n: 'ₙ',
  o: 'ₒ',
  p: 'ₚ',
  r: 'ᵣ',
  s: 'ₛ',
  t: 'ₜ',
  u: 'ᵤ',
  v: 'ᵥ',
  x: 'ₓ',
};

const SUPERSCRIPT_MAP: Record<string, string> = {
  '0': '⁰',
  '1': '¹',
  '2': '²',
  '3': '³',
  '4': '⁴',
  '5': '⁵',
  '6': '⁶',
  '7': '⁷',
  '8': '⁸',
  '9': '⁹',
  '+': '⁺',
  '-': '⁻',
  '−': '⁻',
  '=': '⁼',
  '(': '⁽',
  ')': '⁾',
  i: 'ⁱ',
  n: 'ⁿ',
  '*': '∗',
};

export function decodeXmlEntities(s: string): string {
  return s
    .replace(/&lt;/g, '<')
    .replace(/&gt;/g, '>')
    .replace(/&amp;/g, '&')
    .replace(/&quot;/g, '"')
    .replace(/&#39;/g, "'")
    .replace(/&minus;/g, '−')
    .replace(/&#x([0-9a-fA-F]+);/g, (_, hex) => String.fromCodePoint(Number.parseInt(hex, 16)))
    .replace(/&#([0-9]+);/g, (_, dec) => String.fromCodePoint(Number.parseInt(dec, 10)));
}

function toUnicodeSubscript(s: string): string | undefined {
  if (s.length === 0 || s.length > 6) return undefined;
  let out = '';
  for (const ch of s) {
    const mapped = SUBSCRIPT_MAP[ch];
    if (!mapped) return undefined;
    out += mapped;
  }
  return out;
}

function toUnicodeSuperscript(s: string): string | undefined {
  if (s.length === 0 || s.length > 6) return undefined;
  let out = '';
  for (const ch of s) {
    const mapped = SUPERSCRIPT_MAP[ch];
    if (!mapped) return undefined;
    out += mapped;
  }
  return out;
}

interface XmlNode {
  tag: string;
  children: Array<XmlNode | string>;
}

/**
 * Lightweight recursive-descent XML/MathML fragment parser (no external deps).
 */
function parseMathmlFragment(xml: string): Array<XmlNode | string> {
  let pos = 0;
  function parseNodes(stopTag?: string): Array<XmlNode | string> {
    const nodes: Array<XmlNode | string> = [];
    while (pos < xml.length) {
      if (xml[pos] === '<') {
        if (xml.startsWith('</', pos)) {
          const closeEnd = xml.indexOf('>', pos + 2);
          if (closeEnd === -1) break;
          const tag = xml.slice(pos + 2, closeEnd).trim();
          pos = closeEnd + 1;
          if (stopTag && tag === stopTag) {
            return nodes;
          }
          continue;
        }
        const tagEnd = xml.indexOf('>', pos + 1);
        if (tagEnd === -1) break;
        const inner = xml.slice(pos + 1, tagEnd);
        const selfClosing = inner.endsWith('/');
        const cleanInner = selfClosing ? inner.slice(0, -1).trim() : inner.trim();
        const tagName = cleanInner.split(/\s+/)[0] || '';
        pos = tagEnd + 1;
        if (selfClosing) {
          nodes.push({ tag: tagName, children: [] });
        } else {
          const children = parseNodes(tagName);
          nodes.push({ tag: tagName, children });
        }
      } else {
        const nextLt = xml.indexOf('<', pos);
        const rawText = nextLt === -1 ? xml.slice(pos) : xml.slice(pos, nextLt);
        pos = nextLt === -1 ? xml.length : nextLt;
        const decoded = decodeXmlEntities(rawText);
        if (decoded.length > 0) {
          nodes.push(decoded);
        }
      }
    }
    return nodes;
  }
  return parseNodes();
}

function renderXmlNodesToText(
  nodes: Array<XmlNode | string>,
  slots: Record<string, string>,
): string {
  let out = '';
  for (const n of nodes) {
    if (typeof n === 'string') {
      out += n;
      continue;
    }
    if (/^x[1-9][0-9]*$/.test(n.tag)) {
      out += slots[n.tag] ?? '';
      continue;
    }
    if (n.tag === 'msub' && n.children.length >= 2) {
      const base = renderXmlNodesToText([n.children[0]], slots);
      const sub = renderXmlNodesToText([n.children[1]], slots);
      if (!sub) {
        out += base;
      } else {
        const uSub = toUnicodeSubscript(sub);
        out += uSub ? `${base}${uSub}` : `${base}_${sub}`;
      }
      continue;
    }
    if (n.tag === 'msup' && n.children.length >= 2) {
      const base = renderXmlNodesToText([n.children[0]], slots);
      const sup = renderXmlNodesToText([n.children[1]], slots);
      if (!sup) {
        out += base;
      } else {
        const uSup = toUnicodeSuperscript(sup);
        out += uSup ? `${base}${uSup}` : `${base}^${sup}`;
      }
      continue;
    }
    if (n.tag === 'msubsup' && n.children.length >= 3) {
      const base = renderXmlNodesToText([n.children[0]], slots);
      const sub = renderXmlNodesToText([n.children[1]], slots);
      const sup = renderXmlNodesToText([n.children[2]], slots);
      let piece = base;
      if (sub) {
        const uSub = toUnicodeSubscript(sub);
        piece += uSub ?? `_${sub}`;
      }
      if (sup) {
        const uSup = toUnicodeSuperscript(sup);
        piece += uSup ?? `^${sup}`;
      }
      out += piece;
      continue;
    }
    if (n.tag === 'mover' && n.children.length >= 2) {
      const base = renderXmlNodesToText([n.children[0]], slots);
      const over = renderXmlNodesToText([n.children[1]], slots);
      if (over === '¯' || over === '‾' || over === '̄' || over === '-') {
        out += `${base}\u0304`;
      } else if (over === '^' || over === '̂') {
        out += `${base}\u0302`;
      } else if (over === '~' || over === '̃') {
        out += `${base}\u0303`;
      } else {
        out += base;
      }
      continue;
    }
    if (n.tag === 'mfrac' && n.children.length >= 2) {
      const num = renderXmlNodesToText([n.children[0]], slots);
      const den = renderXmlNodesToText([n.children[1]], slots);
      out += `${num}/${den}`;
      continue;
    }
    out += renderXmlNodesToText(n.children, slots);
  }
  return out;
}

export interface InlineSymbolSpec {
  /** Compact head display replacing `\marker` alone. */
  headDisplay: string;
  /** Optional renderer when `\marker[arg]` has a simple bracket argument (e.g. `\neutral[G]` -> `1_G`). */
  renderBracket?: (arg: string) => string | undefined;
}

const SIMPLE_ARG_RE = /^[A-Za-z0-9']+$/;

/**
 * Compile a `lexicon.tsv` entry into a compact, readable inline Unicode symbol
 * for editor concealment. Returns `undefined` if the entry is prose-only or not
 * suitable for inline command replacement.
 */
export function compileLexiconInlineSymbol(entry: LexiconEntry): InlineSymbolSpec | undefined {
  if (
    !['operator', 'relation', 'relation_neg', 'predicate', 'structop', 'const', 'phrase'].includes(
      entry.category,
    )
  ) {
    return undefined;
  }

  const parsed = parseMathmlFragment(entry.template);

  // Case 1: 0-arity symbol — render the whole MathML template directly.
  if (entry.arity === 0) {
    const text = renderXmlNodesToText(parsed, {}).trim();
    if (text.length === 0 || text.length > 16) return undefined;
    return { headDisplay: text };
  }

  // Case 2: 1-arity `structop` (e.g. `\carrier[G]`, `\groupInv[G]`, `\mul[G]`, `\neutral[G]`).
  if (entry.category === 'structop' && entry.arity === 1) {
    const headOnly = renderXmlNodesToText(parsed, { x1: '' })
      .replace(/\(\s*\)/g, '')
      .replace(/[_^]+$/g, '')
      .trim();
    if (headOnly.length === 0 || headOnly.length > 14) {
      return undefined;
    }
    return {
      headDisplay: headOnly,
      renderBracket: (arg: string) => {
        if (!SIMPLE_ARG_RE.test(arg)) return undefined;
        const full = renderXmlNodesToText(parsed, { x1: arg }).trim();
        if (full.length === 0 || full.length > 18) return undefined;
        return full;
      },
    };
  }

  // Case 3: multi-arity operator/predicate — extract clean operator head (e.g. `\pow` -> `𝒫`, `\funs` -> `Fun`, `\intersect` -> `∩`).
  const emptySlots: Record<string, string> = {};
  for (let i = 1; i <= entry.arity; i++) {
    emptySlots[`x${i}`] = '';
  }
  // Outer parentheses group both operands in the preview. The editor replaces
  // only the command, so keep parentheses that belong to the symbol itself.
  const groupedInfix = entry.category === 'operator' && entry.arity === 2
    && entry.template.startsWith('<mo>(</mo><x1/>')
    && entry.template.endsWith('<x2/><mo>)</mo>');
  const stripped = renderXmlNodesToText(groupedInfix ? parsed.slice(1, -1) : parsed, emptySlots)
    .replace(/\(\s*(?:,\s*)*\)/g, '')
    .replace(/\[\s*(?:,\s*)*\]/g, '')
    .replace(/\{\s*(?:,\s*)*\}/g, '')
    .replace(/[;,]+$/g, '')
    .trim();

  if (stripped.length === 0 || stripped.length > 14) {
    return undefined;
  }
  // Avoid useless replacements where display equals the raw marker name verbatim (unless shorter/styled).
  if (stripped === entry.marker && entry.marker.length > 4) {
    return undefined;
  }
  return { headDisplay: stripped };
}
