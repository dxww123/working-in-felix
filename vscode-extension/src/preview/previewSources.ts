import path from 'node:path';
import { fileKey } from '../verifier/snapshots';
import { matchesDisk, SourceWatches } from '../verifier/sourceWatches';

/** A preview may open before verification has ever visited the graph. */
export class PreviewSources {
  private keys?: Set<string>;
  // Editing invalidates all proof and preview data before the save event.
  // Retain just the previous filenames so a saved import can request a
  // fresh preview. These keys cannot establish a current graph or verdict.
  private lastGraph?: { entry: string; files: Set<string> };
  private readonly watches: SourceWatches;

  constructor(invalidate: () => void) {
    this.watches = new SourceWatches(file => {
      if (this.affects(file)) invalidate();
    });
  }

  clear(forgetNames = true): void {
    if (forgetNames) this.lastGraph = undefined;
    this.keys = undefined;
    this.watches.dispose();
  }

  rememberNames(entry: string, files?: [string, string][]): void {
    if (!files?.length || fileKey(files[files.length - 1][0]) !== fileKey(entry)) return;
    this.lastGraph = {entry: fileKey(entry), files: new Set(files.map(([p]) => path.resolve(p)))};
  }

  includesSavedFile(entry: string, file: string): boolean {
    const key = fileKey(entry);
    if (key === fileKey(file)) return true;
    const graph = this.lastGraph;
    return graph?.entry === key && (graph.files.has(path.resolve(file)) || graph.files.has(fileKey(file)));
  }

  affects(file?: string): boolean {
    if (!file) return true;
    if (!this.keys) return file.toLowerCase().endsWith('.tex');
    return this.keys.has(path.resolve(file)) || this.keys.has(fileKey(file));
  }

  async bind(entry: string, files: [string, string][] | undefined, current: () => boolean): Promise<boolean> {
    if (!current()) return false;
    if (!files) {
      // Legacy CLI. Allow parse-only content, but treat every TeX edit as a
      // potential dependency change and never attach verification to it.
      this.lastGraph = undefined;
      this.watches.add(entry, [entry]);
      return true;
    }
    if (!files.length || fileKey(files[files.length - 1][0]) !== fileKey(entry)) return false;
    this.keys = new Set<string>();
    for (const [name] of files) {
      this.keys.add(path.resolve(name));
      this.keys.add(fileKey(name));
    }
    this.lastGraph = { entry: fileKey(entry), files: this.keys };
    this.watches.add(entry, files.map(([name]) => name));
    return matchesDisk(files, current);
  }
}
