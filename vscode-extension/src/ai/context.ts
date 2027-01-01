import type { SearchIndexStore } from '../search/indexStore';
import { maskTexComments } from '../search/parser';
import { CitationScope } from './importPlanner';
import { retrieve } from './retrieval';
import { cursorHint, felixSkill } from './skill';

export type ProofState = { goal: string; bindings: string[]; hypotheses: string[] };
export interface Input {
  file: string;
  text: string;
  offset: number;
  proof?: ProofState;
  overrides?: Map<string, string>;
}

export interface CompletionContext extends ReturnType<typeof retrieve> {
  prefix: string;
  suffix: string;
  hint: string;
  statement?: string;
  proof?: { goal:string; bindings:string; hypotheses:string };
}

function edges(text: string, max: number) {
  if (text.length <= max) return text;
  return text.slice(0,max/2)+'\n…\n'+text.slice(-max/2);
}

// Keep TeX literal on the wire. JSON-encoded document fragments encouraged
// models to double backslashes or output literal backslash-n sequences.
export function formatPrompt(data: CompletionContext): string {
  const {prefix,suffix,statement,proof,commands,declarations,examples,hint} = data;
  const section = (title: string, body?: string) => body ? title+'\n'+body+'\n\n' : '';
  const facts = (availability: string) => declarations.filter(d=>d.availability===availability)
    .map(d=>d.label+' — '+d.statement).join('\n');
  const refs = section('Notation', commands.join('\n')) +
    section('Visible facts', facts('visible')) + section('Additional facts', facts('import')) +
    section('Examples',examples.join('\n')) + section('Current statement',statement) +
    section('Verified context',proof && [proof.bindings,proof.hypotheses,proof.goal].join('\n')) + hint;
  const escape = (s: string) => s.replace(/<\/?(?:CURSOR|DOCUMENT)>/gi,'');
  return escape(refs)+'\n<DOCUMENT>\n'+escape(prefix)+'<CURSOR>'+escape(suffix)+'\n</DOCUMENT>';
}

export function buildContext(input: Input, store: SearchIndexStore, signal: AbortSignal, budget=8000): CompletionContext {
  signal.throwIfAborted();
  const {file,text,offset,proof,overrides} = input;
  const before = text.slice(0,offset);
  const scope = new CitationScope(store,file,text,offset,overrides);
  const clean = scope.before;
  const { start, proof: marker } = scope.active;
  const block = clean.slice(start);
  const header = marker ? clean.slice(start, marker.start) : block;
  const suffix = text.slice(offset,offset+850);
  const body = marker ? clean.slice(marker.end) : block;
  const left = body.slice(body.lastIndexOf('.')+1).slice(-450).trim();
  const right = maskTexComments(suffix).split(/[.\n]/,1)[0].slice(0,180);
  const claim = (left+' '+right).replace(/\bby\s*$/,'').trim();
  const comment = before.slice(-600).match(/(?:^|\n)\s*%+\s*([^\r\n]+)\r?\n[^\n]*$/)?.[1] ?? '';
  const recent = clean.slice(-2300);
  const goal = proof?.goal ?? edges(header.trim(),800);
  const library = retrieve({file,claim,comment,recent,goal,overrides},store,scope,signal);
  const prefix = before.slice(-2300);
  const data: CompletionContext = {
    ...library, prefix, suffix,
    hint:cursorHint(before,suffix, (block.match(/(?<!\\)\$/g)?.length ?? 0)%2===1),
    statement:start < offset-prefix.length && header ? edges(header.trim(),1000) : undefined,
    proof:proof && {goal:edges(proof.goal,500),bindings:proof.bindings.join('\n').slice(-350),
      hypotheses:proof.hypotheses.join('\n').slice(-650)},
  };
  // Approximate token budget using two bytes per token for mixed English/TeX.
  const tooLarge = () => Buffer.byteLength(felixSkill)+Buffer.byteLength(formatPrompt(data))>budget*2;
  for (const list of [data.examples,data.declarations,data.commands]) {
    while (list.length && tooLarge()) list.pop();
  }
  while (tooLarge() && data.prefix.length>360) data.prefix=data.prefix.slice(220);
  while (tooLarge() && data.suffix.length>120) data.suffix=data.suffix.slice(0,-100);
  if (tooLarge()) data.statement=undefined;
  if (tooLarge()) data.proof=undefined;
  if (tooLarge()) throw new Error('Prompt exceeds the input budget.');
  return data;
}
