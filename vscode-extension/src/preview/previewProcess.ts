import { spawn } from 'node:child_process';

/**
 * Only the most recent preview may start a child. Wait for the old export
 * to close its pipes (and its temporary directory) before starting another.
 */
export class PreviewExports {
  private current?: AbortController;
  private done = Promise.resolve();

  cancel(): void {
    this.current?.abort();
  }

  run<T>(exportPreview: (signal: AbortSignal) => Promise<T>): Promise<T> {
    this.cancel();
    const job = new AbortController();
    this.current = job;
    const result = this.done.then(async () => {
      job.signal.throwIfAborted();
      const value = await exportPreview(job.signal);
      job.signal.throwIfAborted();
      return value;
    });
    const finish = () => {
      if (this.current === job) this.current = undefined;
    };
    this.done = result.then(finish, finish);
    return result;
  }
}

export function runPreviewProcess(
  executable: string,
  args: string[],
  cwd: string,
  env: NodeJS.ProcessEnv,
  signal: AbortSignal,
  captureOutput = true,
): Promise<{code: number | null; stdout: string; stderr: string}> {
  return new Promise((resolve, reject) => {
    signal.throwIfAborted();
    const proc = spawn(executable, args, {
      cwd, env, signal, windowsHide: true,
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    const chunks: Buffer[] = [];
    let stderr = '';
    let failure: Error | undefined;
    proc.stdout.on('data', (chunk: Buffer) => {
      if (!signal.aborted && captureOutput) chunks.push(chunk);
    });
    proc.stderr.on('data', (chunk: Buffer) => {
      if (stderr.length < 16384) stderr += chunk.toString('utf8');
    });
    // An AbortError can arrive before the child's output handles close.
    proc.on('error', err => { failure = err; });
    proc.once('close', code => {
      if (signal.aborted) reject(signal.reason);
      else if (failure) reject(failure);
      else resolve({code, stdout: Buffer.concat(chunks).toString('utf8'), stderr});
    });
  });
}
