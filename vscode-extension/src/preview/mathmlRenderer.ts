import {
  entryUsesAllSlots,
  renderLexiconEntry,
  type RenderLexicon,
  type SourceTemplate,
} from '../lexicon/lexiconLoader';
import { escapeHtml, GREEK_VAR_MAP, literalEnd, renderProse } from './proseMath';
export { escapeHtml } from './proseMath';

export interface DocNode {
  t: string;
  list?: string;
  list_kind?: string;
  v?: string;
  sub?: string;
  p?: number;
  vid?: string;
  ref?: string;
  l?: string;
  r?: string;
  c?: DocNode[];
  lhs?: DocNode[];
  rhs?: DocNode[];
  cat?: string;
  m?: string;
  fallback?: string;
  fb?: DocNode[];
  neg?: boolean;
  head?: boolean;
  prose?: boolean;
  plural?: boolean;
  a?: DocNode[][];
  kind?: string;
  label?: string;
}

export interface CalcRow {
  lhs?: DocNode[];
  rel?: DocNode[];
  rhs?: DocNode[];
  just?: DocNode[];
}

export interface ProofStep {
  k: 'p' | 'sub' | 'calc' | 'omitted' | string;
  c?: DocNode[];
  head?: DocNode[];
  steps?: ProofStep[];
  rows?: CalcRow[];
}

export interface DocVarMeta {
  id: string;
  name: string;
  role?: string;
  desc?: DocNode[];
}

export interface DocIrHeading {
  item: 'heading';
  level: number;
  id: string;
  text: string;
  line: number;
}

export interface DocIrNarrative {
  item: 'narrative';
  text: string;
  line: number;
}

export interface DocIrDecl {
  item: 'decl';
  id: string;
  marker?: string | null;
  kind: string;
  title?: string | null;
  line: number;
  statement?: DocNode[];
  proof?: ProofStep[];
  has_proof?: boolean;
  vars?: DocVarMeta[];
}

export type DocIrItem = DocIrHeading | DocIrNarrative | DocIrDecl;

export interface DocIrModule {
  schema: string;
  source_graph_id?: string;
  render_templates?: SourceTemplate[];
  source_files?: [string, string][];
  id: string;
  path: string;
  title: string;
  is_prelude?: boolean;
  verified?: boolean;
  imports?: string[];
  items: DocIrItem[];
}

export interface VerificationOverlay {
  outcome: 'verified' | 'completed_with_authority' | 'rejected' | 'failed' | 'unverified';
  errorLines: Set<number>;
  errorDeclarations: Set<string>;
}

// Search excerpts have no module context. The preview supplies its own
// scoped formula renderer for text inside and outside the list.
export function renderSourceLists(source: string, renderText = escapeHtml): string | undefined {
  if (!source.includes('\\begin')) return;
  const tags: {tag: 'ol' | 'ul'; hasItem: boolean}[] = [];
  const tokens = /\\\\|\\%|%[^\r\n]*|\\(begin|end)\s*\{(itemize|enumerate)\}|\\item\b|\\texttt\{|\\verb/g;
  let output = '', start = 0;
  let found = false;
  for (let token; (token = tokens.exec(source));) {
    const [raw, direction, kind] = token;
    const stop = literalEnd(source, token.index);
    if (stop > token.index) { tokens.lastIndex = stop; continue; }
    if (!direction && raw !== '\\item') continue;
    const block = tags.at(-1);
    const text = source.slice(start, token.index);
    const tag = kind === 'enumerate' ? 'ol' : 'ul';
    if (direction === 'begin') {
      if (block && !block.hasItem) return;
      output += renderText(text.trimEnd()) + '<' + tag + ' class="flx-conjuncts">';
      tags.push({tag, hasItem: false});
      found = true;
    } else {
      if (!block || (direction === 'end' && (block.tag !== tag || !block.hasItem))) return;
      if (block.hasItem) {
        if (!text.trim() && output.endsWith('<li>')) return;
        output += renderText(text.trim()) + '</li>';
      } else if (text.trim()) return;
      if (direction === 'end') {
        output += '</' + tag + '>';
        tags.pop();
      } else {
        output += '<li>';
        block.hasItem = true;
      }
    }
    start = token.index! + raw.length;
  }
  if (!found || tags.length) return;
  return output + renderText(source.slice(start).trimStart());
}

function renderVarMathml(node: DocNode): string {
  const raw = node.v ?? '';
  const name = GREEK_VAR_MAP[raw] ?? raw;
  const vidAttr = node.vid ? ` data-vid="${escapeHtml(node.vid)}" class="flx-var"` : '';
  const variant = name.length > 1 ? ' mathvariant="italic"' : '';
  let core = `<mi${variant}${vidAttr}>${escapeHtml(name)}</mi>`;

  const sub = node.sub;
  const primes = node.p && node.p > 0 ? '′'.repeat(Math.min(node.p, 4)) : '';

  if (sub && primes) {
    const subNode = /^[0-9]+$/.test(sub)
      ? `<mn>${escapeHtml(sub)}</mn>`
      : `<mi>${escapeHtml(GREEK_VAR_MAP[sub] ?? sub)}</mi>`;
    core = `<msubsup${vidAttr}><mi${variant}>${escapeHtml(name)}</mi>${subNode}<mo>${primes}</mo></msubsup>`;
  } else if (sub) {
    const subNode = /^[0-9]+$/.test(sub)
      ? `<mn>${escapeHtml(sub)}</mn>`
      : `<mi>${escapeHtml(GREEK_VAR_MAP[sub] ?? sub)}</mi>`;
    core = `<msub${vidAttr}><mi${variant}>${escapeHtml(name)}</mi>${subNode}</msub>`;
  } else if (primes) {
    core = `<msup${vidAttr}><mi${variant}>${escapeHtml(name)}</mi><mo>${primes}</mo></msup>`;
  }
  return core;
}

// Only replace the exact inline fallback emitted by Doc IR. Declarations
// use punctuation, while logical lists must retain conjunction semantics.
function blockList(node: DocNode): { tag: 'ol' | 'ul'; items: DocNode[][] } | undefined {
  if (node.t !== 'grp' || (node.list !== 'enumerate' && node.list !== 'itemize')) return;
  const c = node.c;
  if (!c?.length) return;
  const items: DocNode[][] = [];
  if (node.list_kind !== undefined) {
    if (node.list_kind !== 'declaration' || node.list !== 'enumerate' || c.length % 2 !== 1) return;
    const sep = c[1]?.v;
    for (const [i, child] of c.entries()) {
      if (i % 2 === 0) {
        if (child.t !== 'grp' || !child.c?.length || child.list !== undefined) return;
        items.push(child.c);
      } else if (child.t !== 'txt' || (sep !== '; ' && sep !== ' | ') || child.v !== sep) return;
    }
    return {tag: 'ol', items};
  }
  if (c.length < 5 || c.length % 4 !== 1) return;
  for (let i = 0; i < c.length; i += 4) {
    if (i > 0) {
      const [left, join, right] = [c[i - 3], c[i - 2], c[i - 1]];
      if (left.t !== 'txt' || left.v !== ' ' || right.t !== 'txt' || right.v !== ' ' ||
          join.t !== 'kw' || join.ref !== 'builtin#and' || join.v !== 'and') return;
    }
    const operand = c[i];
    if (operand.t !== 'grp' || !operand.c?.length || operand.list) return;
    items.push(listOperand(operand.c));
  }
  return {tag: node.list === 'enumerate' ? 'ol' : 'ul', items};
}

// Item boundaries convey scope. Strip just the enclosing fallback pair,
// keeping parentheses around any proper subexpression.
function listOperand(nodes: DocNode[]): DocNode[] {
  let depth = 0;
  for (const [i, n] of nodes.entries()) {
    if (n.t === 'txt' && n.v === '(') depth++;
    if (n.t === 'txt' && n.v === ')' && depth > 0) depth--;
    if (depth === 0) return i > 1 && i === nodes.length - 1 ? nodes.slice(1, i) : nodes;
  }
  return nodes;
}

// Doc IR v2 stores a singular keyword even for several bound variables.
// As in docgen, only a leading variable, comma, variable marks a group.
// Commas inside the domain or an application belong to that expression.
function quantifier(nodes: DocNode[], i: number): DocNode {
  const node = nodes[i];
  const exists = node.ref === 'builtin#exists' && node.v === 'there exists';
  const forall = node.ref === 'builtin#forall' && node.v === 'for every';
  if (!exists && !forall) return node;
  let j = i + 1;
  while (nodes[j]?.t === 'txt' && !nodes[j].v?.trim()) j++;
  const binder = nodes[j]?.t === 'math' ? nodes[j].c : undefined;
  const grouped = binder?.[0]?.t === 'var' && binder[1]?.t === 'sym' &&
    binder[1].v === ',' && binder[2]?.t === 'var';
  const word = grouped ? (exists ? 'there exist' : 'for all') : node.v!;
  return {...node, v: i === 0 ? word[0].toUpperCase() + word.slice(1) : word};
}

export function renderDocNodes(
  nodes: DocNode[] | undefined,
  lexicon: RenderLexicon,
  inMath: boolean,
  blockLists = !inMath,
  period = false,
): string {
  if (!nodes?.length) return '';
  let out = '';
  for (let i = 0; i < nodes.length; i++) {
    const node = nodes[i];
    // An implication can wrap its whole consequent for inline readers.
    // Only a validated conjunction occupying the entire pair can replace it.
    const wrapped = node.t === 'txt' && node.v === '(' && nodes[i + 2]?.t === 'txt' &&
      nodes[i + 2].v === ')' && nodes[i + 1].list_kind === undefined;
    const candidate = wrapped ? nodes[i + 1] : node;
    const list = blockLists && candidate.list && blockList(candidate);
    if (!list) {
      // A named field in an aggregate has no owner yet. Use the projection
      // with a vacant slot, as in docgen, only for an actual field key.
      const next = nodes[i + 1];
      if (inMath && node.t === 'math_hint' && node.cat === 'structop' && node.m &&
          !node.neg && !node.a?.length && next?.t === 'sym' &&
          next.ref === 'builtin#struct_agg' && next.v === '↦' &&
          !lexicon.lookupFor('structop', node.m, 0, node.ref) &&
          lexicon.lookupFor('structop', node.m, 1, node.ref)) {
        out += renderHintNode({...node, a: [[{t: 'sym', v: '·'}]]}, lexicon, true);
        continue;
      }
      const display = node.t === 'kw' && !inMath ? quantifier(nodes, i) : node;
      out += renderDocNode(display, lexicon, inMath, blockLists);
      continue;
    }
    const {tag, items} = list;
    if (wrapped) i += 2;
    const next = nodes[i + 1];
    const stop = next?.t === 'txt' && ['.', '. ', '.\n'].includes(next.v ?? '');
    const terminal = i === nodes.length - 1 && period;
    if (stop) i++;
    if (terminal) period = false;
    const label = candidate.list_kind === 'declaration' ? 'Declaration items' : 'All of the following';
    out += '<' + tag + ' class="flx-conjuncts" aria-label="' + label + '">';
    for (const [index, item] of items.entries()) {
      const last = index === items.length - 1 && (stop || terminal);
      out += '<li>' + renderDocNodes(item, lexicon, false, true, last) + '</li>';
    }
    out += '</' + tag + '>';
  }
  return period ? out + '.' : out;
}

function renderHintNode(node: DocNode, lexicon: RenderLexicon, inMath: boolean): string {
  const cat = node.cat ?? '';
  const marker = node.m ?? '';
  const args = node.a ?? [];
  const arity = args.length;
  const slots = args.map(a => `<mrow>${renderDocNodes(a, lexicon, true)}</mrow>`);
  const template = (category: string) => {
    const entry = lexicon.lookupFor(category, marker, arity, node.ref);
    // Old unscoped entries have no declared @hide. Never lose a variable
    // in a defining occurrence. Scoped heads list implicit arguments below.
    if (!entry || (node.head && !entry.module && !entryUsesAllSlots(entry, arity))) return undefined;
    return renderLexiconEntry(entry, slots);
  };
  const fallback = () => {
    const name = escapeHtml(node.fallback || marker);
    const params = slots.join('<mo>,</mo>');
    if (cat === 'relation') {
      const op = `<mo>${name}</mo>`;
      return arity ? `<msub>${op}<mrow>${params}</mrow></msub>` : op;
    }
    const symbol = name.length > 1 ? `<mi mathvariant="normal">${name}</mi>` : `<mi>${name}</mi>`;
    return arity ? `${symbol}<mo>(</mo>${params}<mo>)</mo>` : symbol;
  };
  let mathml = template(node.neg ? `${cat}_neg` : cat);
  if (mathml === undefined) {
    const positive = (node.neg ? template(cat) : undefined) ?? fallback();
    mathml = node.neg ? `<mo>¬</mo><mrow>${positive}</mrow>` : positive;
  }
  const ref = node.ref ? ` data-ref="${escapeHtml(node.ref)}"` : '';
  const row = `<mrow class="flx-hint" data-marker="${escapeHtml(marker)}"${ref}>${mathml}</mrow>`;
  return inMath ? row : `<math class="flx-math" title="${escapeHtml(marker)}">${row}</math>`;
}

// Refer to the built-in link, never its spelling. The IR supplies the actual
// symbol, which stays in the same MathML run as its right operand.
const logicLinks = new Set(['builtin#and', 'builtin#or', 'builtin#implies', 'builtin#iff']);
function isLogicLink(n: DocNode): boolean {
  return n.t === 'sym' && !!n.ref && logicLinks.has(n.ref);
}

// As in docgen, allow clauses and top-level set conditions to wrap.
// Only transparent groups can be split. A fraction, subscript, fence or
// operator argument must remain a single MathML tree.
function topLevelMath(nodes: DocNode[], lexicon: RenderLexicon): string {
  let html = '';
  let run: DocNode[] = [];
  let space = '';
  const flush = () => {
    if (run.length) {
      html += `<math class="flx-math"><mrow>${space}${renderDocNodes(run, lexicon, true)}</mrow></math>`;
      space = '';
      run = [];
    }
  };
  const wraps = (n: DocNode): boolean => n.t === 'setcomp' || isLogicLink(n) ||
    ((n.t === 'grp' || n.t === 'math') && !n.list && !!n.c?.some(wraps));
  function visit(seq: DocNode[]) {
    for (const n of seq) {
      if (isLogicLink(n) && run.length) {
        flush();
        html += '<wbr>';
        space = '<mspace width="0.25em"/>';
        run.push(n);
      } else if (n.t === 'setcomp') {
        flush();
        html += renderDocNode(n, lexicon, false, false);
      } else if (n.c && wraps(n)) {
        visit(n.c);
      } else {
        run.push(n);
      }
    }
  }
  visit(nodes);
  flush();
  return html;
}

export function renderDocNode(node: DocNode, lexicon: RenderLexicon, inMath: boolean,
                              blockLists = !inMath): string {
  switch (node.t) {
    case 'txt': {
      const v = node.v ?? '';
      if (!inMath) return escapeHtml(v);
      // MathML trims the spaces flanking English keywords in nested sets.
      const space = '<mspace width="0.24em"/>';
      const core = v.trim();
      if (!core) return v ? space : '';
      return (v.startsWith(' ') ? space : '') + `<mtext>${escapeHtml(core)}</mtext>` +
        (v.endsWith(' ') ? space : '');
    }
    case 'kw': {
      const v = node.v ?? '';
      return inMath
        ? `<mtext class="flx-kw">${escapeHtml(v)}</mtext>`
        : `<span class="flx-kw">${escapeHtml(v)}</span>`;
    }
    case 'var': {
      const mathml = renderVarMathml(node);
      return inMath ? mathml : `<math class="flx-math">${mathml}</math>`;
    }
    case 'num': {
      const v = escapeHtml(node.v ?? '');
      return inMath ? `<mn>${v}</mn>` : `<math class="flx-math"><mn>${v}</mn></math>`;
    }
    case 'sym': {
      const v = escapeHtml(node.v ?? '');
      return inMath ? `<mo>${v}</mo>` : `<math class="flx-math"><mo>${v}</mo></math>`;
    }
    case 'type': {
      const v = escapeHtml(node.v ?? '');
      return inMath
        ? `<mi mathvariant="normal" class="flx-type">${v}</mi>`
        : `<span class="flx-type">${v}</span>`;
    }
    case 'math': {
      if (!inMath) return topLevelMath(node.c ?? [], lexicon);
      return `<mrow>${renderDocNodes(node.c, lexicon, true)}</mrow>`;
    }
    case 'grp': {
      const inner = renderDocNodes(node.c, lexicon, inMath, false);
      return inMath ? `<mrow>${inner}</mrow>` : `<span class="flx-grp">${inner}</span>`;
    }
    case 'fence': {
      const l = escapeHtml(node.l ?? '(');
      const r = escapeHtml(node.r ?? ')');
      const inner = renderDocNodes(node.c, lexicon, true);
      const body = `<mrow><mo>${l}</mo><mrow>${inner}</mrow><mo>${r}</mo></mrow>`;
      return inMath ? body : `<math class="flx-math">${body}</math>`;
    }
    case 'setcomp': {
      const lhs = renderDocNodes(node.lhs, lexicon, true);
      if (inMath) {
        const rhs = renderDocNodes(node.rhs, lexicon, true);
        return `<mrow><mo>{</mo><mrow>${lhs}</mrow><mo lspace="0.28em" rspace="0.28em">∣</mo><mrow>${rhs}</mrow><mo>}</mo></mrow>`;
      }
      const ref = node.ref ? ` data-ref="${escapeHtml(node.ref)}"` : '';
      const rhs = renderDocNodes(node.rhs, lexicon, false, false);
      return `<span class="flx-setcomp"${ref}><math class="flx-math"><mo stretchy="false">{</mo>` +
        `<mrow>${lhs}</mrow><mo stretchy="false" lspace="0.28em" rspace="0">∣</mo></math> ` +
        `<span class="flx-setcomp-pred">${rhs}</span><math class="flx-math"><mo stretchy="false">}</mo></math></span>`;
    }
    case 'phrase':
    case 'hint':
      // v2 includes the subject, number and polarity in the word spans.
      // Older prose hints carry the same information in their fallback tree.
      if (node.t === 'phrase' || node.prose || node.plural) {
        const words = node.t === 'phrase' ? node.c : node.fb;
        if (words?.length) return renderDocNodes(words, lexicon, inMath, blockLists);
        return inMath ? '<mtext>[missing English phrase]</mtext>' : '[missing English phrase]';
      }
      return renderHintNode(node, lexicon, inMath);
    case 'math_hint':
      return renderHintNode(node, lexicon, inMath);
    case 'ref': {
      const inner = renderDocNodes(node.c, lexicon, inMath, false);
      const refAttr = node.ref ? ` data-ref="${escapeHtml(node.ref)}"` : '';
      const cls = node.head ? 'flx-ref flx-ref-head' : 'flx-ref';
      return inMath ? `<mrow class="${cls}"${refAttr}>${inner}</mrow>` : `<span class="${cls}"${refAttr}>${inner}</span>`;
    }
    case 'cite': {
      const label = escapeHtml(node.label ?? '');
      const refAttr = node.ref ? ` title="${escapeHtml(node.ref)}"` : '';
      return `<code class="flx-cite"${refAttr}>${label}</code>`;
    }
    default:
      return node.v ? escapeHtml(node.v) : '';
  }
}

export function renderProofSteps(
  steps: ProofStep[] | undefined,
  lexicon: RenderLexicon,
): string {
  if (!steps || steps.length === 0) {
    return '';
  }
  let out = '<div class="flx-proof-steps">';
  for (const step of steps) {
    if (step.k === 'p') {
      out += `<div class="flx-step">${renderDocNodes(step.c, lexicon, false)}</div>`;
    } else if (step.k === 'omitted') {
      out += `<p class="flx-step flx-omitted">⚠ Proof omitted.</p>`;
    } else if (step.k === 'sub') {
      out += `<div class="flx-subproof">`;
      if (step.head && step.head.length > 0) {
        out += `<div class="flx-subproof-head">${renderDocNodes(step.head, lexicon, false)}</div>`;
      }
      out += renderProofSteps(step.steps, lexicon);
      out += `</div>`;
    } else if (step.k === 'calc') {
      out += `<div class="flx-calc">`;
      if (step.head && step.head.length > 0) {
        out += `<div class="flx-calc-head">${renderDocNodes(step.head, lexicon, false)}</div>`;
      }
      out += `<table class="flx-calc-table"><tbody>`;
      for (const row of step.rows ?? []) {
        const lhs = row.lhs && row.lhs.length > 0 ? `<math class="flx-math">${renderDocNodes(row.lhs, lexicon, true)}</math>` : '';
        const rel = row.rel && row.rel.length > 0 ? `<math class="flx-math">${renderDocNodes(row.rel, lexicon, true)}</math>` : '';
        const rhs = row.rhs && row.rhs.length > 0 ? `<math class="flx-math">${renderDocNodes(row.rhs, lexicon, true)}</math>` : '';
        const just = row.just && row.just.length > 0 ? renderDocNodes(row.just, lexicon, false) : '';
        out += `<tr><td class="calc-lhs">${lhs}</td><td class="calc-rel">${rel}</td><td class="calc-rhs">${rhs}</td><td class="calc-just">${just}</td></tr>`;
      }
      out += `</tbody></table></div>`;
    }
  }
  out += '</div>';
  return out;
}

function kindClass(kind: string): string {
  const k = kind.toLowerCase();
  if (k.includes('def') || k.includes('abbr') || k.includes('sig') || k.includes('rec')) return 'kind-def';
  if (k.includes('struct') || k.includes('inst') || k.includes('constr')) return 'kind-struct';
  if (k.includes('ind') || k.includes('data')) return 'kind-ind';
  if (k.includes('ax')) return 'kind-ax';
  if (k.includes('class') || k.includes('comp')) return 'kind-cls';
  return 'kind-thm';
}

function renderStatement(nodes: DocNode[] | undefined, lexicon: RenderLexicon): string {
  if (!nodes?.length) return '';
  const result = renderDocNodes(nodes, lexicon, false);
  const implicit = new Set<string>();
  function walk(children: DocNode[]) {
    for (const node of children) {
      if (node.t === 'math_hint' && node.head && node.a?.length && node.cat && node.m) {
        const entry = lexicon.lookupFor(node.cat, node.m, node.a.length, node.ref);
        if (entry?.module) {
          node.a.forEach((a, i) => {
            if (!entry.usedSlots[i]) implicit.add(renderDocNodes(a, lexicon, true));
          });
        }
      }
      if (node.c) walk(node.c);
    }
  }
  walk(nodes);
  if (!implicit.size) return result;
  const title = implicit.size === 1 ? 'Implicit parameter' : 'Implicit parameters';
  return result + '<div class="flx-implicit-parameters">' + title +
    ' <math class="flx-math">' + [...implicit].join('<mo>,</mo>') + '</math></div>';
}

export function renderModuleHtml(
  mod: DocIrModule,
  lexicon: RenderLexicon,
  overlay?: VerificationOverlay,
): string {
  if (mod.schema !== 'felix-doc-ir-v1' && mod.schema !== 'felix-doc-ir-v2') {
    throw new Error(`Unsupported Felix preview schema: ${mod.schema}`);
  }
  if (Array.isArray(mod.render_templates)) lexicon = lexicon.withSourceTemplates(mod.render_templates);
  const prose = (text: string) => renderProse(text, lexicon);
  let out = `<header class="flx-doc-header">
    <div>
      <div class="flx-doc-id">${escapeHtml(mod.id)}</div>
      <h1 class="flx-doc-title">${prose(mod.title || mod.id)}</h1>
    </div>`;

  if (overlay && overlay.outcome !== 'unverified') {
    const cls =
      overlay.outcome === 'verified'
        ? 'pill-ok'
        : overlay.outcome === 'completed_with_authority'
          ? 'pill-warn'
          : 'pill-err';
    const label =
      overlay.outcome === 'verified'
        ? '✓ Verified'
        : overlay.outcome === 'completed_with_authority'
          ? '⚠ Checked (Escapes)'
          : '✗ Errors';
    out += `<span class="flx-pill ${cls}">${label}</span>`;
  } else {
    out += `<span class="flx-pill pill-parsed">Parsed Preview</span>`;
  }
  out += `</header>`;

  if (mod.imports && mod.imports.length > 0) {
    out += `<div class="flx-imports">Imports: ${mod.imports.map((imp) => `<code>${escapeHtml(imp)}</code>`).join(' ')}</div>`;
  }

  for (const item of mod.items) {
    if (item.item === 'heading') {
      const level = Math.min(4, Math.max(1, item.level + 1));
      out += `<h${level} class="flx-heading" data-source-line="${item.line}">${prose(item.text)}</h${level}>`;
    } else if (item.item === 'narrative') {
      const lists = renderSourceLists(item.text, prose);
      const tag = lists ? 'div' : 'p';
      out += `<${tag} class="flx-narrative" data-source-line="${item.line}">${lists ?? prose(item.text)}</${tag}>`;
    } else if (item.item === 'decl') {
      const kCls = kindClass(item.kind);
      const marker = item.marker ?? '';
      const hasErr =
        overlay !== undefined &&
        ((marker.length > 0 && overlay.errorDeclarations.has(marker)) ||
          overlay.errorLines.has(item.line));
      const statusBadge = hasErr
        ? '<span class="decl-badge decl-err">✗ error</span>'
        : overlay?.outcome === 'verified'
          ? '<span class="decl-badge decl-ok">✓</span>'
          : '';

      out += `<article class="flx-decl ${kCls}${hasErr ? ' has-error' : ''}" data-source-line="${item.line}" data-decl-id="${escapeHtml(item.id)}">`;
      out += `<div class="flx-decl-head">
        <span class="flx-kind-tag">${escapeHtml(item.kind)}</span>
        ${item.title ? `<span class="flx-decl-title">${prose(item.title)}</span>` : ''}
        ${marker ? `<code class="flx-decl-marker">${escapeHtml(marker)}</code>` : ''}
        <span class="flx-decl-spacer"></span>
        ${statusBadge}
        <span class="flx-decl-line">L${item.line}</span>
      </div>`;
      out += `<div class="flx-decl-stmt">${renderStatement(item.statement, lexicon)}</div>`;
      if (item.has_proof && item.proof && item.proof.length > 0) {
        out += `<details class="flx-proof-block" open><summary>Proof</summary>${renderProofSteps(item.proof, lexicon)}</details>`;
      }
      out += `</article>`;
    }
  }

  return out;
}
