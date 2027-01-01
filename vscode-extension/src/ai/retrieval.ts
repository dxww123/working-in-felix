import type { SearchIndexStore } from '../search/indexStore';
import { compactText, normalizeLookup, tokenize } from '../search/text';
import { CitationScope } from './importPlanner';

interface Query {
  file: string;
  claim: string;
  recent: string;
  goal: string;
  comment: string;
  overrides?: Map<string, string>;
}

const symbols = (text: string) => [...new Set(text.match(/\\[a-zA-Z]+\w*/g) ?? [])];
const prose = (text: string) => text.replace(/\\(?:begin|end|label|auto|obv)\s*\{[^}]*\}/g, ' ');
const terms = (text: string) => tokenize(prose(text)).filter(w =>
  w.length > 1 && !/^(?:let|then|hence|follow|suppose|assume|thus|every|proof|auto|obv|such)$/.test(w));
const citation = /\\(?:auto|obv)\s*\{([^}]*)\}/g;
const citeNames = (s: string) => [...s.matchAll(citation)].flatMap(m=>m[1].split(',').map(x=>x.trim()));

// Compare the structure of short claims even if their variables differ.
function shape(s: string): string[] {
  const tokens = prose(s).replace(/\b(?:Hence|Then|Thus|by|we have)\b/g,' ')
    .match(/\\[A-Za-z]+|[A-Za-z]+|[=<>+*-]/g) ?? [];
  return tokens.map(w => /^[a-zA-Z]$/.test(w) ? '_' : w.toLowerCase());
}

function similarity(a: string[], b: string[]): number {
  if (a.length < 2 || b.length < 2) return 0;
  const pairs = (x: string[]) => new Set(x.slice(1).map((w,i)=>x[i]+' '+w));
  const left = pairs(a), right = pairs(b);
  let shared = 0;
  for (const pair of left) if (right.has(pair)) shared++;
  return 2*shared / (left.size+right.size);
}

function statement(raw: string): string {
  const body = compactText(raw.replace(/\\(?:begin|end|label)\s*\{[^}]*\}|\\item\b/g,' '));
  return body.length > 250 ? body.slice(0,110)+' … '+body.slice(-130) : body;
}

export function retrieve(q: Query, store: SearchIndexStore, scope: CitationScope, signal: AbortSignal) {
  const records = store.getAllRecords();
  const weights = new Map<string,number>();
  const add = (text: string, strength: number) => {
    for (const t of terms(text)) {
      weights.set(t, Math.max(weights.get(t) ?? 0, strength*store.getTokenIdf(t)));
    }
  };
  add(q.claim, 1);
  add(q.comment, .8);
  add(q.goal, q.claim.length < 14 ? .9 : .42);
  if (q.claim.length < 14) add(q.recent.trimEnd().split('.').at(-2)?.slice(-300) ?? '',.65);
  add(q.recent.slice(-450), .24);
  const focus = [...weights].sort((a,b)=>b[1]-a[1]).slice(0,16);
  const important = new Set(symbols(q.claim+' '+q.goal+' '+q.recent.slice(-200)));
  const recurring = new Set(citeNames(q.recent));
  const scores = new Map<number,number>();
  for (const [token,weight] of focus) {
    signal.throwIfAborted();
    const matches = store.getPostings(token);
    if (!matches) continue;
    // Very common words only contribute via names, keeping typing latency bounded.
    const candidates = matches.size > 2800 ? store.getLabelNamePostings(token) : matches;
    if (!candidates) continue;
    for (const idx of candidates) {
      const r = records[idx];
      if (['lexicon','phrase','notation'].includes(r.doc.kind) || r.doc.sourcePath===q.file) continue;
      const name = r.labelTokens.includes(token);
      if (!name && !r.signatureTokens.includes(token)) continue;
      scores.set(idx,(scores.get(idx) ?? 0) + weight*(name ? 1.55 : 1));
    }
  }
  for (const name of recurring) {
    for (const idx of store.getExactLabelIndices(normalizeLookup(name))) {
      const {doc} = records[idx];
      if (doc.sourcePath !== q.file && doc.label === name && !['notation','lexicon','phrase'].includes(doc.kind)) {
        scores.set(idx,(scores.get(idx) ?? 0)+5);
      }
    }
  }
  const ranked = [...scores].map(([idx,score])=>{
    const doc = records[idx].doc;
    const freq = Math.log1p(store.getUsageCount(doc));
    const visible = scope.isVisible(doc.sourcePath);
    return {doc, score:(score/Math.sqrt(3+records[idx].labelTokens.length)+.55*freq)*(visible ? 1.9 : 1)};
  }).sort((a,b)=>b.score-a.score).slice(0,100);

  const target = shape(q.claim.length > 12 ? q.claim : q.goal.slice(-250));
  const examples = new Map<string,number>();
  const matches: {label:string; availability:string; statement:string; score:number}[] = [];
  for (const {doc,score} of ranked) {
    signal.throwIfAborted();
    const availability = scope.classify(doc);
    if (availability === 'invalid' || !doc.label) continue;
    const body = statement(doc.signature);
    const overlap = symbols(body).filter(s=>important.has(s)).length;
    let best = 0;
    for (const u of store.findUsages(doc, 8)) {
      if (u.sourcePath === q.file || q.overrides?.has(u.sourcePath) || !u.excerpt.includes(' by ')) continue;
      const sim = similarity(target,shape(u.excerpt));
      if (sim > best) best = sim;
      if (sim >= .45 && u.excerpt.length < 310 && !/\\(?:begin|end|label)\s*\{/.test(u.excerpt)) {
        examples.set(u.excerpt,sim + (scope.isVisible(u.sourcePath) ? .08 : 0));
      }
    }
    matches.push({label:doc.label,availability,statement:body,
      score:score+2*overlap+12*similarity(target,shape(body))+18*best});
  }
  // Only the live buffer is authoritative for the current module.
  for (const {label, signature, start} of scope.local.values()) {
    if (start < scope.active.start - 24000) continue;
    const body = statement(signature);
    const words = terms(label+' '+body);
    const score = focus.reduce((s,[w,weight])=>s+(words.includes(w)?weight:0),0);
    matches.push({label,availability:'visible',statement:body,
      score:5+.8*score+12*similarity(target,shape(body))+(recurring.has(label)?6:0)});
  }
  const seen = new Set<string>();
  const declarations = matches.sort((a,b)=>b.score-a.score)
    .filter(r=>!seen.has(r.label) && seen.add(r.label)).slice(0,12)
    .map(({score,...row})=>row);

  // Include actual notation templates, including commands discovered through
  // retrieved lemmas. Prefer the correct arity and bracket syntax to prose.
  // Search notation by intent too. A natural-language comment need not
  // contain the name of the macro the user needs.
  const intent = terms(q.comment+' '+q.claim);
  const notation = new Map<number,number>();
  for (const t of intent.slice(0,12)) {
    for (const idx of store.getPostings(t) ?? []) {
      const r = records[idx];
      if (r.doc.kind !== 'notation' && r.doc.kind !== 'lexicon') continue;
      if (!r.nameTokens.includes(t) && !r.purposeTokens.includes(t)) continue;
      const weight = r.nameTokens.includes(t) ? 2 : .5;
      notation.set(idx,(notation.get(idx) ?? 0)+weight*store.getTokenIdf(t));
    }
  }
  const commands: string[] = [];
  const seenBases = new Set(symbols(q.claim+' '+q.recent+' '+q.goal));
  const suggested = [...notation].sort((a,b)=>b[1]-a[1]).map(([i])=>records[i].doc.commandBase)
    .filter(s=>!seenBases.has(s)).slice(0,3);
  const discovered = symbols(declarations.map(d=>d.statement).join(' ')).filter(s=>!seenBases.has(s));
  const bases = new Set([...symbols(q.claim).reverse(),...symbols(q.recent.slice(-350)).reverse(),
    ...suggested,...discovered.slice(0,4),...symbols(q.goal),...symbols(q.recent).reverse(),...discovered]);
  for (const base of bases) {
    const choices = store.getExactBaseIndices(normalizeLookup(base)).map(i=>records[i].doc)
      .filter(d=>d.commandBase===base && (d.kind==='notation' || d.kind==='lexicon'));
    const doc = choices.find(d=>d.kind==='notation') ?? choices[0];
    if (!doc || doc.command.length>115) continue;
    const role = doc.kind === 'notation' ? compactText(doc.purpose.split('|')[0].replaceAll('`',''),65) : '';
    commands.push(doc.command + (role ? ' — '+role : ''));
    if (commands.length===20) break;
  }
  return {commands,declarations,examples:[...examples].sort((a,b)=>b[1]-a[1]).slice(0,3).map(([e])=>e+'.')};
}
