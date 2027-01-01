import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';

type Source = [string, string];

// Read each source once per snapshot with bounded concurrency. Directory
// subscriptions installed before this scan cover changes to earlier files.
export async function matchesDisk(files: Source[], live: () => boolean): Promise<boolean> {
  let next = 0;
  const worker = async () => {
    while (live() && next < files.length) {
      const [file, expected] = files[next++];
      try {
        const bytes = await fs.promises.readFile(file);
        if (createHash('sha256').update(bytes).digest('hex') !== expected) return false;
      } catch {
        return false;
      }
    }
    return live();
  };
  const matches = await Promise.all(Array.from({length: Math.min(8, files.length)}, worker));
  return live() && matches.every(Boolean);
}

// VS Code's workspace watcher may start receiving events seconds after the
// extension activates. Subscribe synchronously to each local source directory
// as well. Share handles across graphs and release them with the last owner.
export class SourceWatches {
  private readonly owners = new Map<string, Set<string>>();
  private readonly dirs = new Map<string, {handle: fs.FSWatcher; refs: number}>();

  constructor(private readonly changed: (path?: string) => void) {}

  add(owner: string, files: string[]): void {
    const owned = this.owners.get(owner) ?? new Set<string>();
    this.owners.set(owner, owned);
    for (const file of files) {
      const dir = path.dirname(file);
      if (owned.has(dir)) continue;
      let item = this.dirs.get(dir);
      if (!item) {
        const handle = fs.watch(dir, { persistent: false }, (kind, name) => {
          if (this.dirs.get(dir)?.handle !== handle) return;
          if (name && !name.toLowerCase().endsWith('.tex')) return;
          // A rename can add a higher priority candidate absent from the graph.
          this.changed(kind === 'change' && name ? path.resolve(dir, name) : undefined);
        });
        handle.on('error', () => {
          if (this.dirs.get(dir)?.handle === handle) this.changed();
        });
        item = {handle, refs: 0};
        this.dirs.set(dir, item);
      }
      item.refs++;
      owned.add(dir);
    }
  }

  remove(owner: string): void {
    for (const dir of this.owners.get(owner) ?? []) {
      const item = this.dirs.get(dir);
      if (item && --item.refs === 0) {
        this.dirs.delete(dir);
        item.handle.close();
      }
    }
    this.owners.delete(owner);
  }

  dispose(): void {
    for (const owner of this.owners.keys()) this.remove(owner);
  }
}
