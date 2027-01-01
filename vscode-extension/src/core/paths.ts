import path from 'node:path';

/** Fold Windows cache keys only. Keep the original spelling for disk access. */
export function pathKey(file: string): string {
  const absolute = path.resolve(file);
  return process.platform === 'win32' ? absolute.toLowerCase() : absolute;
}

/** A different Windows volume or UNC share yields an absolute relative() result. */
export function libraryRelativePath(root: string, file: string): string | undefined {
  const rel = path.relative(root, file);
  if (!rel || path.isAbsolute(rel) || rel === '..' || rel.startsWith('..' + path.sep)) {
    return undefined;
  }
  return rel.split(path.sep).join('/');
}
