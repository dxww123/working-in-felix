// Felix top-level environments that introduce declarations. An attached
// proof has no independent label and is never a search result.
const claims = [
  'theorem', 'proposition', 'lemma', 'corollary', 'classification', 'claim', 'composition',
] as const;
const definitions = [
  'definition', 'recursive-definition', 'abbreviation', 'struct', 'signature',
  'construction', 'inductive', 'datatype',
] as const;
export const DECLARATION_KINDS = [...claims, ...definitions, 'instance', 'axiom'] as const;
export type SearchCommandKind = typeof DECLARATION_KINDS[number] | 'structure-item' | 'notation' | 'phrase' | 'lexicon';
export const PROOF_KINDS: ReadonlySet<SearchCommandKind> = new Set(claims);
export const DEF_GROUP_KINDS: ReadonlySet<SearchCommandKind> = new Set([...definitions, 'instance', 'axiom', 'structure-item']);
export const CONSTRUCT_KINDS: ReadonlySet<SearchCommandKind> = new Set([...definitions, 'notation', 'phrase', 'lexicon']);

export type ImportVisibility = 'visible' | 'not_imported' | 'same_file' | 'unknown';

export type KindFilterGroup = 'all' | 'notation' | 'def' | 'thm';

export interface SearchDocument {
  id: string;
  /** Display command or label, e.g. `\BorelSigmaAlgebra{X}` or `membership_rec_one_closure_unique`. */
  command: string;
  /** Leading TeX macro (e.g. `\BorelSigmaAlgebra`) or declaration label. */
  commandBase: string;
  /** Snake-case canonical label (may be empty for prose phrases). */
  label: string;
  kind: SearchCommandKind;
  /** Library-relative directory, e.g. `measure` or `algebra/ring`. */
  namespace: string;
  /** Human-readable purpose, NOTATION.md role, or TeX section intro. */
  purpose: string;
  section: string;
  /** Full TeX statement (proof omitted) or notation syntax signature. */
  signature: string;
  /** Library-relative POSIX path, e.g. `measure/borel.tex`. */
  sourcePath: string;
  /** Original file path before linking (`NOTATION.md`, `lexicon.tsv`, or `.tex` path). */
  originFile: string;
  lineStart: number;
  lineEnd: number;
  arity?: number;
  /** Argument placeholder names extracted from notation (e.g. `['I', 'f', 'i']`). */
  argNames: string[];
  /** True for `lexicon.tsv` `structop` entries that take `[G]` bracket arguments. */
  bracketArgs: boolean;
  /** Raw MathML template from `lexicon.tsv` for rich Webview rendering. */
  mathmlTemplate?: string;
  /** Compact Unicode symbol preview for Quick Pick / badges. */
  unicodePreview?: string;
  /** Direct `\import{...}` relative paths of the declaring `.tex` file. */
  imports: string[];
  /** Key used to match usages (`\Macro` for notation, label for declarations). */
  usageKey: string;
  /** Linked `.tex` declaration ID when this entry came from `NOTATION.md` or `lexicon.tsv`. */
  declarationId?: string;
  /** 1-based line number in `NOTATION.md` when originated there. */
  notationLine?: number;
}

export interface SearchUsage {
  target: string;
  targetKind: 'notation' | 'label';
  sourcePath: string;
  line: number;
  excerpt: string;
}

export interface ParsedTexFile {
  relativePath: string;
  mtimeMs: number;
  size: number;
  imports: string[];
  documents: SearchDocument[];
  usages: SearchUsage[];
}

export interface SearchFilterOptions {
  kindGroup?: KindFilterGroup;
  namespace?: string;
  importedOnly?: boolean;
  limit?: number;
  /** Current library-relative POSIX path of the active `.tex` file, if any. */
  currentFile?: string;
  /** Omit saved records for this library-relative file when using live editor declarations. */
  excludeFile?: string;
  /** Optional explicit intent hint (`construct` | `prove`). */
  intendedKind?: 'construct' | 'prove';
}

export interface SearchResultItem {
  doc: SearchDocument;
  linkedDeclaration?: SearchDocument;
  score: number;
  reasons: string[];
  visibility: ImportVisibility;
  usageCount: number;
}

export interface SearchIndexStats {
  phase: 'empty' | 'partial' | 'ready';
  libraryRoot?: string;
  totalDocuments: number;
  totalTexFiles: number;
  indexedTexFiles: number;
  totalUsages: number;
  lastBuildMs: number;
  fromCache: boolean;
}

export interface SearchResponse {
  query: string;
  effectiveQuery: string;
  appliedFilters: {
    kindGroup: KindFilterGroup;
    namespace?: string;
    importedOnly: boolean;
  };
  confidence: 'high' | 'low';
  missingCoreTerms: string[];
  results: SearchResultItem[];
  partialResults: SearchResultItem[];
  timingMs: number;
  stats: SearchIndexStats;
}
