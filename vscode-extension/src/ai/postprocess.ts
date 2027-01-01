import { activeDeclaration, boundaries, maskTexComments, readSource } from '../search/declarationScope';

const mathOpen = (s: string) => (s.match(/(?<!\\)\$/g)?.length ?? 0)%2 === 1;

// Do not strip a brace that belongs to a nested command inside the gap.
function rightBoundary(text: string, left: string, suffix: string): string {
  // A model can copy the suffix and keep generating after it, including
  // across a wrapped line. A long exact match is a reliable stopping point.
  for (const anchor of [suffix.slice(0,36), suffix.split('\n',1)[0]]) {
    if (anchor.trim().length < 8) continue;
    const copied = text.indexOf(anchor);
    if (copied >= 0) return text.slice(0,copied);
  }
  for (let n=Math.min(text.length,suffix.length); n>0; n--) {
    const overlap = suffix.slice(0,n);
    if (!text.endsWith(overlap)) continue;
    if (n>=4 && /\w/.test(overlap)) return text.slice(0,-n);
    if (!/^[}\]).,$]+$/.test(overlap)) continue;
    const joined = left+text.slice(0,-n);
    const closings = suffix.match(/^[}\])]+/)?.[0] ?? '';
    const formula = joined.slice(joined.lastIndexOf('$')+1);
    let extra = false;
    for (const [open,close] of [['{','}'],['[',']'],['(',')']]) {
      if (!overlap.includes(close)) continue;
      const depth = formula.split(open).length-formula.split(close).length;
      if (depth !== closings.split(close).length-1) extra = true;
    }
    if (extra || (overlap.includes('$') && !mathOpen(joined))) continue;
    return text.slice(0,-n);
  }
  return text;
}

/** Normalize plain TeX without treating $ or backslashes as snippet syntax. */
export function cleanSuggestion(raw: string, before: string, after: string): string | undefined {
  let result = raw.replace(/\r\n/g, '\n').trimEnd();
  const fence = /^```(?:tex|latex|felix)?[ \t]*\n([\s\S]*?)\n```$/i.exec(result.trim());
  if (fence) result = fence[1].trimEnd();
  if (!result || /```|\\(?:import|input|include|write18)\b|<\/?(?:think|analysis|CURSOR|DOCUMENT)>|^(?:here (?:is|are)|sure[!,]|wait[!,]|explanation:|以下是|当然[，。])/im.test(result)) return;
  const line = before.slice(before.lastIndexOf('\n') + 1);
  if (line.trim().length >= 3 && result.startsWith(line)) result = result.slice(line.length);
  // A model may echo the JSON escaping of macros. Reject malformed TeX,
  // preserving intentional line breaks (two backslashes at end of line).
  if (/\\\\[A-Za-z]/.test(result)) return;
  const left = maskTexComments(before);
  const inside = mathOpen(left);
  const suffix = after.replace(/\r\n/g,'\n').slice(0,1200);
  if (/\s$/.test(before) || /[({[]$/.test(before)) result = result.trimStart();
  const fragment = line.match(/\$[^$]*$/)?.[0];
  if (inside && fragment && result.startsWith(fragment) && (fragment.length>1 || /^\$\S/.test(result))) {
    result = result.slice(fragment.length);
  }
  if (inside && /[({[]$/.test(before) && result.startsWith(before.at(-1)!)) result = result.slice(1);
  if (!inside) {
    const word = line.match(/\b[a-zA-Z]{3,}$/)?.[0];
    if (word && result.startsWith(word)) result=result.slice(word.length);
    const repeated = line.match(/\b[a-zA-Z]{4,} $/)?.[0];
    if (repeated && result.startsWith(repeated)) result=result.slice(repeated.length);
    if (/[a-zA-Z]$/.test(before) && result.startsWith('$')) result=' '+result;
  }
  if (/\bby$/.test(before) && result.startsWith('\\')) result = ' ' + result;
  for (const tag of boundaries(maskTexComments(result))) {
    if (!/\n[ \t]*$/.test(result.slice(0, tag.start))) continue;
    result = result.slice(0, tag.start).trimEnd();
    break;
  }
  result = rightBoundary(result,left,suffix);
  // Keep short multi-line steps. Stop at a complete sentence if the model
  // wanders into commentary, starts a proof in a statement, or trails off.
  const boundary = /\.(?=\s+\S)/.exec(result);
  if (boundary) {
    const rest = result.slice(boundary.index+1);
    if (/^[ \t]+\S/.test(rest) || !result.endsWith('.') || result.split('\n').length>4 ||
        !activeDeclaration(left).proof) {
      result=result.slice(0,boundary.index+1);
    }
  }
  if (!result.trim() || before.endsWith(result) || /(?:\.{3}|…)/.test(result)) return;
  if (!mathOpen(left+result) && /[A-Za-z]$/.test(result) && suffix.startsWith('$')) result+=' ';
  if ((!suffix || /^\s*\n/.test(suffix)) && /\\(?:auto|obv)(?:\{[^{}]*\})?$/.test(result)) result+='.';
  const incomplete = /\\(?:obv|auto)\s*\{[^{}]*$/.test(result);
  if (incomplete && !/^[^{}]*\}/.test(suffix.slice(0, 150))) return;
  if (result.includes('%') && !readSource(line + result).valid(line.length, line.length + result.length)) return;
  return result;
}
