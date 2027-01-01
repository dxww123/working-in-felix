import crypto from 'node:crypto';

export interface LineCol {
  /** 0-based line number (VS Code convention). */
  line: number;
  /** 0-based UTF-16 code unit offset within the line (VS Code convention). */
  character: number;
}

export interface TextRange {
  start: LineCol;
  end: LineCol;
}

/**
 * Compute SHA-256 hex digest of UTF-8 text (matches `felix-cli` `source_hash`).
 */
export function sha256Utf8(text: string): string {
  return crypto.createHash('sha256').update(Buffer.from(text, 'utf8')).digest('hex');
}

/** CLI offsets include a UTF-8 BOM. The editor may strip it on opening.
 * Use the recorded digest to distinguish that case from a changed document.
 */
export function sourcePrefixBytes(text: string, expectedHash: string): 0 | 3 | undefined {
  if (sha256Utf8(text) === expectedHash) return 0;
  return sha256Utf8('\uFEFF' + text) === expectedHash ? 3 : undefined;
}

/**
 * Convert a 0-based UTF-8 byte offset (including any leading UTF-8 BOM if present in `text`)
 * into a 0-based `{ line, character }` in UTF-16 code units for VS Code.
 */
export function utf8ByteOffsetToLineCol(text: string, byteOffset: number): LineCol {
  const target = Math.max(0, byteOffset);
  let bytes = 0;
  let line = 0;
  let character = 0;

  let i = 0;
  while (i < text.length && bytes < target) {
    const code = text.codePointAt(i)!;
    const utf16Len = code > 0xffff ? 2 : 1;
    const utf8Len = code <= 0x7f ? 1 : code <= 0x7ff ? 2 : code <= 0xffff ? 3 : 4;

    if (bytes + utf8Len > target) {
      break;
    }
    bytes += utf8Len;
    if (code === 0x0a) {
      line += 1;
      character = 0;
    } else {
      character += utf16Len;
    }
    i += utf16Len;
  }

  return { line, character };
}

/**
 * Convert a 0-based UTF-8 byte range `[startByte, endByte)` into a VS Code-compatible
 * 0-based UTF-16 `{ start, end }` range.
 */
export function utf8ByteRangeToRange(
  text: string,
  startByte: number,
  endByte: number,
): TextRange {
  const start = utf8ByteOffsetToLineCol(text, startByte);
  const end = utf8ByteOffsetToLineCol(text, Math.max(startByte, endByte));
  return { start, end };
}

/**
 * Convert `felix-cli`'s 1-based line and 1-based Unicode scalar column (counted after
 * any leading UTF-8 BOM, per `crates/felix-cli/src/diagnostics/source.rs`) into a
 * 0-based UTF-16 `{ line, character }`.
 */
export function scalarLineColToUtf16(
  text: string,
  oneBasedLine: number,
  oneBasedScalarCol: number,
): LineCol {
  const lineIdx = Math.max(0, oneBasedLine - 1);
  const lines = text.split('\n');
  if (lineIdx >= lines.length) {
    const lastLine = Math.max(0, lines.length - 1);
    return { line: lastLine, character: (lines[lastLine] ?? '').replace(/\r$/, '').length };
  }
  const rawLine = lines[lineIdx] ?? '';
  const hasBom = lineIdx === 0 && rawLine.startsWith('\uFEFF');
  let i = hasBom ? 1 : 0;
  let scalars = 0;
  const targetScalars = Math.max(0, oneBasedScalarCol - 1);

  while (i < rawLine.length && scalars < targetScalars) {
    const code = rawLine.codePointAt(i)!;
    if (code === 0x0d) {
      break;
    }
    const utf16Len = code > 0xffff ? 2 : 1;
    i += utf16Len;
    scalars += 1;
  }

  return { line: lineIdx, character: i };
}

/**
 * Extract the exact UTF-8 byte slice `[startByte, endByte)` from a JS string.
 */
export function sliceUtf8Bytes(text: string, startByte: number, endByte: number): string {
  const buf = Buffer.from(text, 'utf8');
  const a = Math.max(0, Math.min(startByte, buf.length));
  const b = Math.max(a, Math.min(endByte, buf.length));
  return buf.subarray(a, b).toString('utf8');
}
