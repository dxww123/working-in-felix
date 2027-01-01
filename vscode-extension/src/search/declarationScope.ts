import { DECLARATION_KINDS, PROOF_KINDS } from './models';

type Kind = typeof DECLARATION_KINDS[number];
const topLevel = new Set<string>([...DECLARATION_KINDS, 'proof']);
const acceptsProof = new Set<string>([...PROOF_KINDS, 'construction', 'instance']);

/** All offsets are UTF-16 offsets in the original editor buffer. */
interface Span { start: number; end: number }
interface Boundary extends Span {
  kind: Kind | 'proof';
  name: string;
  opening: boolean;
}
export interface Declaration extends Span {
  kind: Kind | 'structure-item';
  label: string;
  title: string;
  signature: string;
  structure?: string;
}

export function isEscaped(text: string, index: number): boolean {
  let start = index;
  while (start > 0 && text[start - 1] === '\\') start--;
  return (index - start) % 2 === 1;
}

/**
 * Preserve source offsets, including CRLF and surrogate pairs. While editing,
 * hide only the tail after a stray %. When indexing, discard the entire bad
 * line and record it so an affected declaration cannot become a fact.
 */
export function maskTexComments(text: string, invalid?: Span[]): string {
  if (!text.includes('%')) return text;
  const lines = text.split('\n');
  let start = 0;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    let pos = line.indexOf('%');
    while (pos !== -1 && isEscaped(line, pos)) pos = line.indexOf('%', pos + 1);
    if (pos !== -1) {
      const width = line.endsWith('\r') ? line.length - 1 : line.length;
      if (invalid && line.slice(0, pos).trim()) {
        invalid.push({ start, end: start + width });
        pos = 0;
      }
      lines[i] = line.slice(0, pos) + ' '.repeat(width - pos) + line.slice(width);
    }
    start += line.length + 1;
  }
  return lines.join('\n');
}

// Consume TeX line breaks before matching a control word. Gaps (including
// masked line comments) are allowed before the brace, never inside the name.
export function* boundaries(text: string): Generator<Boundary> {
  for (const m of text.matchAll(/\\\\|\\(begin|end)\s*\{([a-z-]+)(\*?)\}/g)) {
    if (!topLevel.has(m[2])) continue;
    yield {
      start: m.index!, end: m.index! + m[0].length, opening: m[1] === 'begin',
      kind: m[2] as Boundary['kind'], name: m[2] + m[3],
    };
  }
}

/**
 * The current proof owns the preceding claim, construction or instance even
 * across blank lines and prose. A new declaration closes an implicit proof.
 */
export function activeDeclaration(before: string): { start: number; proof?: Span } {
  let open: Boundary | undefined;
  let pending: number | undefined;
  let start = before.length;
  for (const tag of boundaries(before)) {
    if (tag.opening) {
      // A new declaration can recover from a missing closing tag. Never
      // release the owner of an unfinished proof this way.
      if (open && (tag.kind === 'proof' || open.kind === 'proof')) break;
      start = tag.kind === 'proof' && pending !== undefined ? pending : tag.start;
      open = tag;
      pending = undefined;
    } else if (open?.name === tag.name) {
      if (acceptsProof.has(tag.kind)) pending = start;
      open = undefined;
    }
  }
  return { start: open ? start : pending ?? before.length, proof: open?.kind === 'proof' ? open : undefined };
}

// Some older sources put a proof inside the statement environment.
function withoutProof(text: string): string {
  for (const proof of text.matchAll(/\\begin\s*\{(?:sub)?proof\*?\}/g)) {
    if (!isEscaped(text, proof.index!)) return text.slice(0, proof.index).trimEnd();
  }
  return text;
}

/** An item is citable only in an immediate enumerate list of a closed struct. */
function* structureItems(body: string, offset: number, structure: string): Generator<Declaration> {
  const stack: string[] = [];
  const tokens = /\\\\|\\(begin|end)\s*\{([^{}\s]+)\}|\\item\b(?:\s*\\label\{([^{}]+)\})?/g;
  let item: {start: number; label: string; content: number} | undefined;
  for (const m of body.matchAll(tokens)) {
    if (m[0] === '\\\\') continue;
    const [, direction, name, rawLabel] = m;
    if (direction === 'begin') {
      stack.push(name);
      continue;
    }
    if (direction === 'end' && stack.at(-1) !== name) return;
    if (stack.length === 1 && /^enumerate\*?$/.test(stack[0])) {
      if (item) {
        const signature = body.slice(item.start, m.index).trimEnd();
        const title = body.slice(item.content, m.index).trim();
        const start = offset + item.start;
        if (title) yield {
          kind: 'structure-item', label: item.label, structure, title, signature: withoutProof(signature),
          start, end: start + signature.length,
        };
      }
      item = rawLabel?.trim()
        ? {start: m.index!, label: rawLabel.trim(), content: m.index! + m[0].length}
        : undefined;
    }
    if (direction === 'end') stack.pop();
  }
}

/** Read the same complete statements for the disk index and unsaved buffer. */
export function readSource(raw: string) {
  const invalid: Span[] = [];
  const text = maskTexComments(raw, invalid);
  const valid = (start: number, end: number) => {
    let lo = 0, hi = invalid.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      if (invalid[mid].end <= start) lo = mid + 1;
      else hi = mid;
    }
    return lo === invalid.length || invalid[lo].start >= end;
  };
  return { text, valid, declarations: declarations(text, valid) };
}

function* declarations(text: string, valid: (start: number, end: number) => boolean): Generator<Declaration> {
  const header = /(?:\s*\[([^\]]*)\])?\s*\\label\{([^{}]+)\}/y;
  let open: Boundary | undefined;
  for (const tag of boundaries(text)) {
    if (tag.kind === 'proof') continue;
    if (tag.opening) {
      open = tag;
      continue;
    }
    const begin = open;
    open = undefined;
    if (!begin || begin.name !== tag.name) continue;
    if (!valid(begin.start, tag.end)) continue;
    header.lastIndex = begin.end;
    const match = header.exec(text);
    const label = match?.[2].trim();
    if (!match || !label || header.lastIndex > tag.start) continue;
    yield {
      kind: tag.kind, label, title: match[1] ?? '', start: begin.start, end: tag.end,
      signature: withoutProof(text.slice(begin.start, tag.end)),
    };
    if (tag.kind === 'struct') {
      yield* structureItems(text.slice(header.lastIndex, tag.start), header.lastIndex, label);
    }
  }
}
