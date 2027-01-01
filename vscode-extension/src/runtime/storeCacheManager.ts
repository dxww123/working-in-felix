import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';

export function sha256File(filePath: string): string | undefined {
  try {
    const hash = crypto.createHash('sha256');
    const fd = fs.openSync(filePath, 'r');
    try {
      const buf = Buffer.allocUnsafe(64 * 1024);
      let n: number;
      while ((n = fs.readSync(fd, buf, 0, buf.length, null)) > 0) {
        hash.update(buf.subarray(0, n));
      }
    } finally {
      fs.closeSync(fd);
    }
    return hash.digest('hex');
  } catch {
    return undefined;
  }
}

const namespaces = ['v2heads', 'v2drafts', 'v2indices', 'v2blocks', 'v2refs', 'v2meta'] as const;
type Namespace = typeof namespaces[number] | 'other';

interface Usage {
  files: number;
  bytes: number;
}

export interface StoreStats {
  total: Usage;
  groups: Record<Namespace, Usage>;
  incomplete: boolean;
}

// Never recursively scan an arbitrary custom path or a linked directory.
export function isValidFelixStoreDir(dir: string): boolean {
  try {
    const stat = (file: string) => fs.lstatSync(file, { throwIfNoEntry: false });
    if (!stat(dir)?.isDirectory()) return false;
    if (stat(path.join(dir, '.felix-store'))?.isFile()) return true;
    const objects = path.join(dir, 'objects');
    return Boolean(stat(objects)?.isDirectory()
      && namespaces.some(name => stat(path.join(objects, name))?.isDirectory()));
  } catch {
    return false;
  }
}

/** Read-only, best-effort snapshot. Only the user's explicit scan enumerates the store. */
export async function inspectStoreStats(storeDir: string): Promise<StoreStats | undefined> {
  if (!isValidFelixStoreDir(storeDir)) return undefined;
  const usage = (): Usage => ({ files: 0, bytes: 0 });
  const stats: StoreStats = {
    total: usage(),
    groups: {
      v2heads: usage(), v2drafts: usage(), v2indices: usage(),
      v2blocks: usage(), v2refs: usage(), v2meta: usage(), other: usage(),
    },
    incomplete: false,
  };

  // Count files on disk once regardless of how many modules reference a block.
  const dirs: { dir: string; group: Namespace }[] = [{ dir: storeDir, group: 'other' }];
  const objects = path.join(storeDir, 'objects');
  while (dirs.length) {
    const { dir, group } = dirs.pop()!;
    let names: string[];
    try {
      names = await fs.promises.readdir(dir);
    } catch {
      stats.incomplete = true;
      continue;
    }
    // Bound pending filesystem requests on large stores without blocking the editor.
    const batch = 32;
    for (let i = 0; i < names.length; i += batch) {
      await Promise.all(names.slice(i, i + batch).map(async name => {
        const file = path.join(dir, name);
        try {
          const stat = await fs.promises.lstat(file);
          if (stat.isDirectory()) {
            const namespace = dir === objects ? namespaces.find(n => n === name) : undefined;
            dirs.push({ dir: file, group: namespace ?? group });
          } else if (stat.isFile()) {
            stats.groups[group].files++;
            stats.groups[group].bytes += stat.size;
            stats.total.files++;
            stats.total.bytes += stat.size;
          }
        } catch {
          // A concurrent verifier may have retired an object during the scan.
          stats.incomplete = true;
        }
      }));
    }
  }
  return stats;
}
