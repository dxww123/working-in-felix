// TeX in narrative paragraphs has no resolved declaration IDs. Only expand
// unambiguous, validated source templates and a small presentation vocabulary.
// The formal statement renderer always uses resolved Doc IR references.
import { renderLexiconEntry, type LexiconEntry, type RenderLexicon } from '../lexicon/lexiconLoader';

export function escapeHtml(s: string): string {
  return s
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}
export const GREEK_VAR_MAP: Record<string, string> = {
  alpha: 'α',
  beta: 'β',
  gamma: 'γ',
  delta: 'δ',
  epsilon: 'ε',
  varepsilon: 'ε',
  zeta: 'ζ',
  eta: 'η',
  theta: 'θ',
  iota: 'ι',
  kappa: 'κ',
  lambda: 'λ',
  mu: 'μ',
  nu: 'ν',
  xi: 'ξ',
  pi: 'π',
  rho: 'ρ',
  sigma: 'σ',
  tau: 'τ',
  upsilon: 'υ',
  phi: 'φ',
  varphi: 'φ',
  chi: 'χ',
  psi: 'ψ',
  omega: 'ω',
  Gamma: 'Γ',
  Delta: 'Δ',
  Theta: 'Θ',
  Lambda: 'Λ',
  Xi: 'Ξ',
  Pi: 'Π',
  Sigma: 'Σ',
  Phi: 'Φ',
  Psi: 'Ψ',
  Omega: 'Ω',
};
const SIGNS = new Map(Object.entries({
  ...GREEK_VAR_MAP,
  le: '≤', leq: '≤', ge: '≥', geq: '≥', ne: '≠', neq: '≠', lt: '<', gt: '>',
  in: '∈', notin: '∉', ni: '∋', subset: '⊂', subseteq: '⊆', supset: '⊃', supseteq: '⊇',
  cup: '∪', cap: '∩', emptyset: '∅', varnothing: '∅', setminus: '∖', times: '×', cdot: '⋅',
  forall: '∀', exists: '∃', neg: '¬', land: '∧', lor: '∨', iff: '⇔', implies: '⇒',
  infty: '∞', int: '∫', iint: '∬', iiint: '∭', sum: '∑', prod: '∏', partial: '∂',
  nabla: '∇', pm: '±', mp: '∓', approx: '≈', sim: '∼', equiv: '≡', circ: '∘',
  to: '→', rightarrow: '→', leftarrow: '←', mapsto: '↦', Rightarrow: '⇒', Leftrightarrow: '⇔',
  langle: '⟨', rangle: '⟩', lvert: '|', rvert: '|', lVert: '‖', rVert: '‖', mid: '∣',
  cong: '≅', simeq: '≃', asymp: '≍', bullet: '∙', ell: 'ℓ', flat: '♭', nmid: '∤', trianglelefteq: '⊴',
  otimes: '⊗', oplus: '⊕', bigoplus: '⨁', bigotimes: '⨂', bigcap: '⋂', bigcup: '⋃', coprod: '∐',
  wedge: '∧', vee: '∨', dashv: '⊣', vdash: '⊢', colon: ':', lfloor: '⌊', rfloor: '⌋', Vert: '‖', vert: '|',
  leftrightarrow: '↔', longrightarrow: '⟶', longleftarrow: '⟵', longleftrightarrow: '⟷',
  Longrightarrow: '⟹', Longleftarrow: '⟸', Longleftrightarrow: '⟺', hookrightarrow: '↪',
  hookleftarrow: '↩', downarrow: '↓', uparrow: '↑',
  ldots: '…', cdots: '⋯', dots: '…', '|': '‖', '{': '{', '}': '}', '$': '$', '%': '%',
}));
const UPRIGHT = new Set('sin cos tan cot sec csc sinh cosh tanh coth arcsin arccos arctan log exp ln inf sup min max lim limsup liminf det dim ker arg deg'.split(' '));
const BLACKBOARD = new Map(Object.entries({C:'ℂ', H:'ℍ', N:'ℕ', P:'ℙ', Q:'ℚ', R:'ℝ', Z:'ℤ'}));
const MAX_OUTPUT = 256 * 1024;

function literal(c: string): string {
  if (/^\d$/.test(c)) return '<mn>' + c + '</mn>';
  if (/^\p{L}$/u.test(c)) return '<mi>' + escapeHtml(c) + '</mi>';
  return '<mo>' + escapeHtml(c === '-' ? '−' : c) + '</mo>';
}

// Unicode scripts occur alongside TeX scripts in handwritten prose.
// Normalize only script glyphs, never mathematical alphabets or operators.
function scriptKind(ch: string): '^' | '_' | undefined {
  if (/[⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻᴬᴮꟲᴰᴱꟳᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾꟴᴿᵀᵁⱽᵂᵅᵝᵞᵟᵋᶿᶥᵠᵡ]/u.test(ch)) return '^';
  if (/[₀-₎ₐ-ₜᵢⱼᵣᵤᵥᵦᵧᵨᵩᵪ]/u.test(ch)) return '_';
  return undefined;
}

class Formula {
  private pos = 0;
  private readonly infixes: boolean;
  constructor(private readonly text: string, private readonly lexicon: RenderLexicon) {
    this.infixes = [...text.matchAll(/\\([a-zA-Z]+)/g)].some(m => lexicon.proseInfix(m[1]));
  }

  private skipSpace(): void {
    while (/\s/.test(this.text[this.pos] ?? '')) this.pos++;
  }

  private take(): string {
    const cp = this.text.codePointAt(this.pos);
    if (cp === undefined) throw new Error('Incomplete formula');
    const ch = String.fromCodePoint(cp);
    this.pos += ch.length;
    return ch;
  }

  private word(): string {
    const start = this.pos;
    while (/[a-zA-Z]/.test(this.text[this.pos] ?? '')) this.pos++;
    return this.text.slice(start, this.pos) || this.take();
  }

  sequence(close = '', depth = 0, single = false): string {
    let result = '';
    const nested: string[] = [];
    let normStart: number | undefined;
    while (true) {
      this.skipSpace();
      const ch = this.text[this.pos] ?? '';
      if (!nested.length && (close === '\\}' ? this.text.startsWith(close, this.pos) : ch === close)) {
        this.pos += close.length;
        return result ? '<mrow>' + result + '</mrow>' : '';
      }
      if (!ch || ch === '}') throw new Error('Missing delimiter');
      // Only a top-level comma separates the slots in f[M](g(x,y),z).
      // A parenthesized infix operand is consumed by base itself.
      if (single) {
        if (ch === '[' || (ch === '(' && !this.infixes)) nested.push(ch === '[' ? ']' : ')');
        else if (ch === ')' || ch === ']') {
          if (nested.pop() !== ch) throw new Error('Unbalanced argument');
        } else if (!nested.length && ch === ',') throw new Error('Unexpected argument');
      }
      let atom = this.base(depth, single);
      if (!atom) continue;
      // Scripts on a closing norm bar belong to the entire fenced term.
      if (atom === '<mo>‖</mo>' || atom === '<mo>∥</mo>') {
        if (normStart === undefined) {
          normStart = result.length;
        } else {
          atom = '<mrow>' + result.slice(normStart) + atom + '</mrow>';
          result = result.slice(0, normStart);
          normStart = undefined;
        }
      }
      atom = this.postfix(atom, depth);
      const rule = this.infixes && this.takeInfix();
      if (rule) {
        const rhs = this.postfix(this.base(depth), depth);
        // In prose an ungrouped chain has no resolved precedence.
        if (!rhs || this.takeInfix()) throw new Error('Expected two grouped operands');
        const html = renderLexiconEntry(rule, [atom, rhs]);
        if (!html) throw new Error('Invalid binary template');
        atom = '<mrow class="flx-hint" data-marker="' + escapeHtml(rule.marker) + '">' + html + '</mrow>';
      }
      result += atom;
      if (result.length > MAX_OUTPUT) throw new Error('Oversized formula');
    }
  }

  private takeInfix(): LexiconEntry | undefined {
    const start = this.pos;
    if (this.text[start] !== '\\') return;
    this.pos++;
    const rule = this.lexicon.proseInfix(this.word());
    this.skipSpace();
    // A scripted TeX sign is not the declared two-hole infix.
    if (rule && !/[_^]/.test(this.text[this.pos] ?? '')) return rule;
    this.pos = start;
    return undefined;
  }

  private base(depth: number, single = false): string {
    if (depth > 48) throw new Error('Nested too deeply');
    this.skipSpace();
    let atom: string;
    if (this.infixes && this.text[this.pos] === '(') {
      this.pos++;
      atom = '<mrow><mo>(</mo>' + this.sequence(')', depth + 1) + '<mo>)</mo></mrow>';
    } else if ((single || this.infixes) && this.text.startsWith('\\{', this.pos)) {
      this.pos += 2;
      atom = '<mrow><mo>{</mo>' + this.sequence('\\}', depth + 1) + '<mo>}</mo></mrow>';
    } else {
      atom = this.atom(depth);
    }
    return atom;
  }

  private postfix(atom: string, depth: number): string {
    if (!atom) return '';
    atom = this.scripts(atom, depth);
    // A parenthesized argument list stays with the operator it follows.
    while (this.infixes && this.text[this.pos] === '(') {
      this.pos++;
      const args = '<mo>(</mo>' + this.sequence(')', depth + 1) + '<mo>)</mo>';
      atom = this.scripts('<mrow>' + atom + args + '</mrow>', depth);
      if (atom.length > MAX_OUTPUT) throw new Error('Oversized expression');
    }
    return atom;
  }

  private scripts(atom: string, depth: number): string {
    let sub: string | undefined, sup: string | undefined;
    this.skipSpace();
    while (true) {
      const ch = this.text[this.pos] ?? '';
      let script: '^' | '_' | undefined;
      let body = '';
      if (ch === '_' || ch === '^') {
        this.pos++;
        script = ch;
        body = this.atom(depth + 1, false);
      } else if (/['′″‴]/.test(ch)) {
        script = '^';
        let primes = '';
        while (/['′″‴]/.test(this.text[this.pos] ?? '')) primes += this.take().replace("'", '′');
        body = '<mo>' + primes + '</mo>';
      } else {
        script = scriptKind(ch);
        if (!script) break;
        while (scriptKind(this.text[this.pos] ?? '') === script) body += literal(this.take().normalize('NFKC'));
        body = '<mrow>' + body + '</mrow>';
      }
      if (script === '_' ? sub : sup) throw new Error('Duplicate script');
      if (!body) throw new Error('Missing script');
      if (script === '_') sub = body;
      else sup = body;
      this.skipSpace();
    }
    if (sub && sup) atom = '<msubsup>' + atom + sub + sup + '</msubsup>';
    else if (sub) atom = '<msub>' + atom + sub + '</msub>';
    else if (sup) atom = '<msup>' + atom + sup + '</msup>';
    return atom;
  }

  private atom(depth: number, runs = true): string {
    if (depth > 48) throw new Error('Nested too deeply');
    this.skipSpace();
    const ch = this.take();
    if (ch === '{') return this.sequence('}', depth + 1) || '<mrow></mrow>';
    if (ch === '\\') return this.command(this.word(), depth + 1);
    if ('^_}$%&#'.includes(ch)) throw new Error('Unsupported TeX');
    if (/[0-9]/.test(ch)) {
      const start = this.pos - 1;
      if (runs) while (/[0-9]/.test(this.text[this.pos] ?? '')) this.pos++;
      return '<mn>' + this.text.slice(start, this.pos) + '</mn>';
    }
    return literal(ch);
  }

  private indexed(entry: LexiconEntry, depth: number): string {
    this.pos++; // [
    const args = [this.sequence(']', depth, true)];
    if (entry.arity > 1) {
      this.skipSpace();
      if (this.take() !== '(') throw new Error('Expected indexed arguments');
      if (entry.arity === 3) args.push(this.sequence(',', depth, true));
      args.push(this.sequence(')', depth, true));
    }
    if (args.some(arg => !arg)) throw new Error('Empty indexed argument');
    const html = renderLexiconEntry(entry, args);
    if (!html) throw new Error('Invalid indexed template');
    return '<mrow class="flx-hint" data-marker="' + escapeHtml(entry.marker) + '">' + html + '</mrow>';
  }

  private source(name: string, rules: ReadonlyMap<number, LexiconEntry | null>, depth: number, neg: boolean): string {
    const args: string[] = [];
    this.skipSpace();
    const max = Math.max(...rules.keys());
    while (args.length < Math.min(max, 32)) {
      const ch = this.text[this.pos];
      if (max === 1 && !rules.has(0) && !args.length && /^[\p{L}\d\\]$/u.test(ch ?? '')) {
        args.push(this.atom(depth, false));
        break;
      }
      // Brackets choose the projection with an explicit owner, even
      // when the same command also has a bare field template.
      if (ch !== '{' && (ch !== '[' || args.length || (max !== 1 && rules.has(0)))) break;
      this.pos++;
      const arg = this.sequence(ch === '[' ? ']' : '}', depth);
      if (!arg) throw new Error('Empty argument');
      args.push(arg);
      this.skipSpace();
    }
    const entry = rules.get(args.length);
    if (!entry) throw new Error('Missing or ambiguous template');
    const inverse = neg && ['relation','predicate'].includes(entry.category)
      ? this.lexicon.lookupFor(entry.category + '_neg', entry.marker, args.length, entry.module + '#' + entry.marker)
      : undefined;
    const html = renderLexiconEntry(inverse ?? entry, args);
    if (!html) throw new Error('Invalid expansion');
    return '<mrow class="flx-hint" data-marker="' + escapeHtml(entry.marker) + '" title="\\' +
      escapeHtml(name) + '">' + (neg && !inverse ? '<mo>¬</mo>' : '') + html + '</mrow>';
  }

  private command(name: string, depth: number): string {
    this.skipSpace();
    const bracketed = this.text[this.pos] === '[';
    const indexed = bracketed && this.lexicon.proseIndexed(name);
    if (indexed) return this.indexed(indexed, depth);
    const rules = this.lexicon.proseCommand(name);
    // A unary field takes a bracketed owner. A raw TeX comparison
    // must not take the next operand as a subscript.
    if (rules && (bracketed || rules.get(1)?.category !== 'structop' || rules.has(0))) {
      return this.source(name, rules, depth, false);
    }
    if (name === 'not') {
      this.skipSpace();
      if (this.take() !== '\\') throw new Error('Expected relation');
      const rel = this.word(), entries = this.lexicon.proseCommand(rel);
      if (!entries) throw new Error('Unknown relation');
      return this.source(rel, entries, depth, true);
    }
    const glyph = SIGNS.get(name);
    if (glyph) return literal(glyph);
    if (UPRIGHT.has(name)) return '<mi mathvariant="normal">' + name + '</mi>';
    if (['left', 'right', '!', 'limits'].includes(name)) return '';
    if (/^(?:big|Big)g?[lrm]?$/.test(name)) return this.atom(depth, false);
    if ([',', ';', ':', ' ', 'quad', 'qquad'].includes(name)) {
      const em = name === 'quad' ? '1' : name === 'qquad' ? '2' : '0.2';
      return '<mspace width="' + em + 'em"/>';
    }
    const next = () => this.atom(depth, false);
    if (['mathrel', 'mathord', 'mathop'].includes(name)) return next();
    if (name === 'binom') return '<mrow><mo>(</mo><mfrac linethickness="0">' +
      next() + next() + '</mfrac><mo>)</mo></mrow>';
    if (name === 'xrightarrow' || name === 'xleftarrow') {
      const arrow = name === 'xrightarrow' ? '→' : '←';
      return '<mover><mo>' + arrow + '</mo>' + next() + '</mover>';
    }
    if (name === 'pmod') return '<mrow><mo>(</mo><mi mathvariant="normal">mod</mi>' +
      next() + '<mo>)</mo></mrow>';
    if (['frac','tfrac','dfrac'].includes(name)) return '<mfrac>' + next() + next() + '</mfrac>';
    if (name === 'sqrt') {
      this.skipSpace();
      if (this.text[this.pos] === '[') {
        this.pos++;
        const index = this.sequence(']', depth);
        return '<mroot>' + next() + index + '</mroot>';
      }
      return '<msqrt>' + next() + '</msqrt>';
    }
    if (['hat', 'widehat', 'bar', 'overline', 'dot', 'ddot', 'tilde', 'widetilde', 'vec'].includes(name)) {
      const signs = new Map(Object.entries({hat:'^', widehat:'^', bar:'¯', overline:'¯', dot:'˙', ddot:'¨', tilde:'~', widetilde:'~', vec:'→'}));
      return '<mover accent="true">' + next() + '<mo>' + signs.get(name) + '</mo></mover>';
    }
    if (name === 'operatorname' && this.text.startsWith('{\\textsf{', this.pos)) return next();
    if (['mathbb','mathrm','operatorname','text','textsf','mathsf','mathbf','mathcal'].includes(name)) {
      this.skipSpace();
      let text = this.take();
      if (text === '{') {
        const end = this.text.indexOf('}', this.pos);
        text = this.text.slice(this.pos, end);
        if (end < 0 || /[{}\\]/.test(text)) throw new Error('Unsupported text');
        this.pos = end + 1;
      } else if (!/^[A-Za-z0-9]$/.test(text) || name === 'text' || name === 'operatorname') {
        throw new Error('Expected text');
      }
      if (name === 'text') return '<mtext>' + escapeHtml(text) + '</mtext>';
      const bb = name === 'mathbb' && BLACKBOARD.get(text);
      if (bb) return '<mi>' + bb + '</mi>';
      const style = name === 'mathbb' ? 'double-struck' : name === 'mathbf' ? 'bold'
        : name === 'mathcal' ? 'script' : name === 'mathsf' || name === 'textsf' ? 'sans-serif' : 'normal';
      const tag = /^\d+$/.test(text) ? 'mn' : 'mi';
      return '<' + tag + ' mathvariant="' + style + '">' + escapeHtml(text) + '</' + tag + '>';
    }
    throw new Error('Unknown control');
  }
}

/** Skip over literal examples before looking for list or formula delimiters. */
export function literalEnd(text: string, i: number): number {
  if (text.startsWith('\\texttt{', i)) {
    let level = 1;
    for (let j = i + 8; j < text.length; j++) {
      if (text[j] === '\\') j++;
      else if (text[j] === '{') level++;
      else if (text[j] === '}' && --level === 0) return j + 1;
    }
  }
  if (text.startsWith('\\verb', i)) {
    const marker = i + (text[i + 5] === '*' ? 6 : 5);
    const ch = text[marker];
    if (ch && !/[a-zA-Z\s]/.test(ch)) {
      const end = text.indexOf(ch, marker + 1);
      if (end >= 0) return end + 1;
    }
  }
  return i;
}

/** Scan delimiters independently so one malformed formula does not consume the next. */
export function renderProse(text: string, lexicon: RenderLexicon): string {
  let html = '', start = 0, i = 0;
  while (i < text.length) {
    const ch = text[i];
    if (ch === '`') {
      const end = text.indexOf(ch, i + 1);
      if (end >= 0) { i = end + 1; continue; }
    }
    if (ch === '\\' && !['(', '['].includes(text[i + 1])) {
      const stop = literalEnd(text, i);
      if (stop > i) {
        const from = text.startsWith('\\texttt{', i) ? 8 : text[i + 5] === '*' ? 7 : 6;
        html += escapeHtml(text.slice(start, i)) + '<code>' + escapeHtml(text.slice(i + from, stop - 1)) + '</code>';
        start = i = stop;
      } else i += 2;
      continue;
    }
    if (ch !== '\\' && ch !== '$') { i++; continue; }
    const close = ch === '$' ? (text[i + 1] === '$' ? '$$' : '$')
      : text[i + 1] === '(' ? '\\)' : '\\]';
    const from = i + close.length;
    let end = from;
    while (end < text.length && !text.startsWith(close, end)) {
      if (text[end] === '$' || (text[end] === '\\' && ['(', '[', ')', ']'].includes(text[end + 1]))) break;
      end += text[end] === '\\' ? 2 : 1;
    }
    if (!text.startsWith(close, end)) { i = from; continue; }
    const display = close === '$$' || close === '\\]';
    const next = end + close.length;
    html += escapeHtml(text.slice(start, i));
    let body = '';
    const src = text.slice(from, end);
    const label = display && src.match(/\\tag\{([.a-zA-Z0-9-]{1,64})\}\s*$/);
    if (src.length <= 8192) {
      try { body = new Formula(label ? src.slice(0, label.index) : src, lexicon).sequence(); }
      catch { /* Keep unsupported TeX visible, including its delimiters. */ }
    }
    if (!body) {
      html += '<code class="flx-tex-fallback">' + escapeHtml(text.slice(i, next)) + '</code>';
    } else {
      const mode = display ? 'block' : 'inline';
      const math = '<math class="flx-math flx-prose-math" display="' + mode + '">' + body + '</math>';
      html += label
        ? '<span class="flx-equation">' + math + '<span class="flx-eqno">(' + escapeHtml(label[1]) + ')</span></span>'
        : math;
    }
    start = i = next;
  }
  return html + escapeHtml(text.slice(start));
}
