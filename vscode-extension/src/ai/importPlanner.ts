import type { SearchIndexStore } from '../search/indexStore';
import type { SearchDocument } from '../search/models';
import { normalizeLookup } from '../search/text';
import { activeDeclaration, isEscaped, maskTexComments, readSource, type Declaration } from '../search/declarationScope';

export function importsOf(text: string): string[] {
  const clean = maskTexComments(text);
  const imports: string[] = [];
  for (const m of clean.matchAll(/\\import\s*\{([^{}]+)\}/g)) {
    if (!isEscaped(clean, m.index!)) imports.push(m[1].trim().replace(/\\/g, '/'));
  }
  return imports;
}

export function safeModule(name: string): boolean {
  return /^[\w./-]+\.tex$/i.test(name) && !name.startsWith('/') &&
    !name.split('/').some(s => !s || s === '.' || s === '..');
}

export type CitationStatus = 'visible' | 'import' | 'invalid';

/** A request-scoped view of the saved graph plus unsaved editor buffers. */
export class CitationScope {
  private readonly visible = new Set<string>(['prelude.tex']);
  readonly local = new Map<string, Declaration>();
  readonly before: string;
  readonly active: ReturnType<typeof activeDeclaration>;
  private readonly checked = new Map<string, boolean>();

  constructor(private readonly store: SearchIndexStore, readonly file: string,
    text: string, offset: number, private readonly overrides = new Map<string, string>()) {
    const source = readSource(text.slice(0, offset));
    this.before = source.text;
    this.active = activeDeclaration(this.before);
    for (const declaration of source.declarations) {
      if (declaration.end > this.active.start) break;
      this.local.set(declaration.label, declaration);
    }
    this.include(importsOf(text));
  }

  private deps(name: string): readonly string[] | undefined {
    const raw = this.overrides.get(name);
    return raw === undefined ? this.store.directImports(name) : importsOf(raw);
  }

  private include(names: string[], target = this.visible): void {
    while (names.length) {
      const module = names.pop()!;
      if (target.has(module) || module === this.file) continue;
      target.add(module);
      names.push(...(this.deps(module) ?? []));
    }
  }

  private canImport(module: string, visiting = new Set<string>()): boolean {
    if (!safeModule(module) || module === this.file || visiting.has(module)) return false;
    const known = this.checked.get(module);
    if (known !== undefined) return known;
    visiting.add(module);
    const deps = this.deps(module);
    const ok = !!deps && deps.every(d => this.canImport(d, visiting));
    visiting.delete(module);
    this.checked.set(module, ok);
    return ok;
  }

  classify(doc: SearchDocument): CitationStatus {
    if (doc.sourcePath === this.file) return this.local.has(doc.label) ? 'visible' : 'invalid';
    if (this.overrides.has(doc.sourcePath)) return 'invalid';
    if (this.visible.has(doc.sourcePath)) return 'visible';
    return this.canImport(doc.sourcePath) ? 'import' : 'invalid';
  }

  isVisible(module: string): boolean {
    return this.visible.has(module) && !this.overrides.has(module);
  }

  /** Resolve only citations intersecting the insertion, including partial labels. */
  plan(before: string, inserted: string, after: string): string[] | undefined {
    const text = maskTexComments(before + inserted + after);
    const needed = new Set<string>();
    for (const match of text.matchAll(/\\(?:obv|auto)\s*\{([^{}]*)\}/g)) {
      if (isEscaped(text, match.index!) || match.index! + match[0].length <= before.length ||
          match.index! >= before.length + inserted.length) continue;
      for (const raw of match[1].split(',')) {
        const label = raw.trim();
        if (this.local.has(label)) continue;
        const docs = this.store.getExactLabelIndices(normalizeLookup(label))
          .map(i => this.store.getAllRecords()[i].doc)
          .filter(d => d.label === label && !['lexicon','notation','phrase'].includes(d.kind));
        if (!label || docs.length !== 1) return undefined;
        const status = this.classify(docs[0]);
        if (status === 'invalid') return undefined;
        if (status === 'import') needed.add(docs[0].sourcePath);
      }
    }
    // If B imports A, adding B already covers both.
    for (const name of [...needed]) {
      const covered = new Set<string>();
      this.include([name], covered);
      for (const other of needed) {
        if (other !== name && covered.has(other)) needed.delete(other);
      }
    }
    return [...needed].sort();
  }
}

export function importEdit(text: string, paths: string[]): { offset: number; text: string } {
  const eol = text.includes('\r\n') ? '\r\n' : '\n';
  const last = [...maskTexComments(text).matchAll(/^[ \t]*\\import\s*\{[^{}\n]+\}[^\n]*(?:\n|$)/gm)].at(-1);
  const offset = last ? last.index! + last[0].length : 0;
  const prefix = offset && text[offset - 1] !== '\n' ? eol : '';
  const lines = paths.map(p => '\\import{' + p + '}').join(eol);
  return { offset, text: prefix + lines + eol + (last ? '' : eol) };
}
