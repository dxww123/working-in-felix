import fs from 'node:fs';
import path from 'node:path';
import { candidatePlatformTargets, PLATFORM_SPECS, type VsCodePlatformTarget } from './platformTargets';
import { sha256File } from './storeCacheManager';

interface Bundle {
  executable: string;
  target: VsCodePlatformTarget;
  digest: string;
}

/** Check the packaged file and its staging inventory as one unit. An
 * installation that contains a broken native build must not silently run a
 * different command from PATH. Missing targets retain the existing fallback.
 */
export function findBundle(
  extensionPath: string,
  platform: string = process.platform,
  arch: string = process.arch,
): Bundle | undefined {
  for (const target of candidatePlatformTargets(platform, arch)) {
    const filename = PLATFORM_SPECS[target].felixExe;
    const directory = path.join(extensionPath, 'bin', target);
    const executable = path.join(directory, filename);
    const manifest = path.join(directory, 'manifest.json');
    if (!fs.existsSync(manifest) && !fs.existsSync(executable)) continue;
    const inventory = JSON.parse(fs.readFileSync(manifest, 'utf8'));
    const entry = inventory.binaries?.felix;
    const digest = sha256File(executable);
    if (!digest || inventory.target !== target || entry?.file !== filename
        || entry.sizeBytes !== fs.statSync(executable).size || entry.sha256 !== digest) {
      throw new Error('Felix binary does not match its package manifest for ' + target);
    }
    return {target, executable, digest};
  }
  return undefined;
}
