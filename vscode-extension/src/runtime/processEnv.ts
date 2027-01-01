/** The automatic setting leaves any inherited CLI budget intact. */
export function buildFelixProcessEnv(
  { atpTotalBytes }: { atpTotalBytes: number },
  parent: NodeJS.ProcessEnv = process.env,
): NodeJS.ProcessEnv {
  const env: NodeJS.ProcessEnv = {
    ...parent,
    FELIX_PROFILE: '1',
    FELIX_EDITOR_SOURCES: '1',
  };
  if (atpTotalBytes !== 0) {
    env.FELIX_ATP_TOTAL_BYTES = String(atpTotalBytes);
  }
  for (const key of ['FELIX_WORKLOAD_FILE', 'FELIX_DUMP_NATIVE_DIR', 'FELIX_DUMP_FAILED_DIR']) {
    delete env[key];
  }
  return env;
}
