#!/usr/bin/env node
/**
 * Cross-platform binary staging script for felix-vscode.
 *
 * Stages the native `felix(.exe)` binary into `bin/<vscode-target>/` for any of
 * the 6 VS Code platform targets:
 *   win32-x64 | win32-arm64 | linux-x64 | linux-arm64 | darwin-x64 | darwin-arm64
 *
 * Examples:
 *   node scripts/stage-binaries.mjs
 *   node scripts/stage-binaries.mjs --target linux-x64 --felix ../verifier/target/x86_64-unknown-linux-gnu/release/felix
 *   node scripts/stage-binaries.mjs --target win32-x64 --clean-other-targets
 */

import crypto from 'node:crypto';
import fs from 'node:fs';
import { homedir } from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');

const TARGETS = {
  'win32-x64': { felixExe: 'felix.exe', isWindows: true },
  'win32-arm64': { felixExe: 'felix.exe', isWindows: true },
  'linux-x64': { felixExe: 'felix', isWindows: false },
  'linux-arm64': { felixExe: 'felix', isWindows: false },
  'darwin-x64': { felixExe: 'felix', isWindows: false },
  'darwin-arm64': { felixExe: 'felix', isWindows: false },
};

function parseArgs(argv) {
  const hostTarget = `${process.platform}-${process.arch}`;
  const opts = {
    target: hostTarget,
    felix: process.env.FELIX_BIN_SRC || '',
    forPackage: false,
    cleanOtherTargets: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--target' && argv[i + 1]) {
      opts.target = argv[++i];
    } else if (a === '--felix' && argv[i + 1]) {
      opts.felix = argv[++i];
    } else if (a === '--for-package') {
      opts.forPackage = true;
    } else if (a === '--clean-other-targets') {
      opts.cleanOtherTargets = true;
    } else if (a === '--help' || a === '-h') {
      console.log(
        `Usage: node scripts/stage-binaries.mjs [options]
  --target <target>         One of: ${Object.keys(TARGETS).join(', ')} (default: ${hostTarget})
  --felix <path>            Source binary (required for cross-platform staging unless FELIX_BIN_SRC is set)
  --for-package             Build with remapped paths or check a supplied binary before packaging
  --clean-other-targets     Remove other bin/<target>/ folders before staging`,
      );
      process.exit(0);
    } else {
      throw new Error(`Unknown argument: ${a}`);
    }
  }
  if (!Object.hasOwn(TARGETS, opts.target)) {
    throw new Error(
      `Unsupported target '${opts.target}'. Expected one of: ${Object.keys(TARGETS).join(', ')}`,
    );
  }
  if (opts.target !== hostTarget && !opts.felix) {
    throw new Error(
      'Cross-platform staging requires the target binary via --felix or FELIX_BIN_SRC.',
    );
  }
  return opts;
}

// Rust panic locations can contain the full checkout path even in release builds.
// Use a separate target directory so packaging leaves the development build alone.
function buildForPackage() {
  const verifier = path.resolve(ROOT, '..', 'verifier');
  const targetDir = path.join(verifier, 'target', 'vsix');
  const flags = process.env.CARGO_ENCODED_RUSTFLAGS ??
    (process.env.RUSTFLAGS || '').trim().split(/\s+/).join('\x1f');
  const remap = '--remap-path-prefix=' + fs.realpathSync(verifier) + '=.';
  const output = execFileSync('cargo', [
    'build', '--locked', '--release', '-p', 'felix-cli', '--target-dir', targetDir,
    '--message-format=json-render-diagnostics',
  ], {
    cwd: verifier, stdio: ['ignore', 'pipe', 'inherit'], encoding: 'utf8',
    env: {
      ...process.env,
      CARGO_ENCODED_RUSTFLAGS: [flags, remap].filter(Boolean).join('\x1f'),
      CARGO_PROFILE_RELEASE_STRIP: 'debuginfo',
    },
  });
  // A configured Cargo build target adds a target triple to the output path.
  for (const line of output.trim().split(/\r?\n/)) {
    const artifact = JSON.parse(line);
    if (artifact.reason === 'compiler-artifact' && artifact.target?.name === 'felix' && artifact.executable) {
      return artifact.executable;
    }
  }
  throw new Error('Cargo did not report a felix executable.');
}

// Cross-target builds cannot run a native smoke test on the packaging host.
function matchesTarget(bytes, target) {
  if (bytes.length < 64) return false;
  const [os, arch] = target.split('-');
  const arm = arch === 'arm64';
  if (os === 'win32') {
    const pe = bytes.readUInt32LE(0x3c);
    return bytes.toString('ascii', 0, 2) === 'MZ' && pe + 6 <= bytes.length &&
      bytes.readUInt32LE(pe) === 0x4550 && bytes.readUInt16LE(pe + 4) === (arm ? 0xaa64 : 0x8664);
  }
  const magic = bytes.readUInt32BE(0);
  if (os === 'linux') {
    return magic === 0x7f454c46 && bytes[4] === 2 && bytes[5] === 1 &&
      bytes.readUInt16LE(18) === (arm ? 183 : 62);
  }
  const cpu = arm ? 0x0100000c : 0x01000007;
  if (magic === 0xcffaedfe) return bytes.readUInt32LE(4) === cpu;
  // Universal Mach-O files carry one architecture record per slice.
  if (magic !== 0xcafebabe && magic !== 0xcafebabf) return false;
  const stride = magic === 0xcafebabe ? 20 : 32;
  const count = bytes.readUInt32BE(4);
  if (8 + count * stride > bytes.length) return false;
  for (let i = 0; i < count; i++) {
    if (bytes.readUInt32BE(8 + i * stride) === cpu) return true;
  }
  return false;
}

function checkPackageBinary(filePath, target) {
  const bytes = fs.readFileSync(filePath);
  if (!matchesTarget(bytes, target)) {
    throw new Error(`Expected a verifier binary for ${target}. Check --target and --felix.`);
  }
  const home = homedir();
  const local = [path.resolve(ROOT, '..'), home].filter(p => p !== path.parse(p).root);
  if (local.some(p => bytes.includes(p) || bytes.includes(Buffer.from(p, 'utf16le'))) ||
      /[a-z]:[\\/]users[\\/][^\\/\0]+[\\/]|\/(?:home|Users)\/[^/\0]+\//i.test(bytes.toString('latin1'))) {
    throw new Error('The verifier contains local paths. Rebuild with --remap-path-prefix before packaging.');
  }
}

function sha256File(filePath) {
  const hash = crypto.createHash('sha256');
  hash.update(fs.readFileSync(filePath));
  return hash.digest('hex');
}

function ensureExecBit(filePath, isWindows) {
  if (!isWindows) {
    fs.chmodSync(filePath, 0o755);
  }
}

function cleanStaleFiles(targetDir, keepNames) {
  const keep = new Set(keepNames.map((n) => n.toLowerCase()));
  for (const entry of fs.readdirSync(targetDir, { withFileTypes: true })) {
    if (!keep.has(entry.name.toLowerCase())) {
      fs.rmSync(path.join(targetDir, entry.name), { recursive: true, force: true });
      console.log(`[stage] Removed obsolete staged file ${entry.name}`);
    }
  }
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  const spec = TARGETS[opts.target];
  const binRoot = path.join(ROOT, 'bin');
  const targetDir = path.join(binRoot, opts.target);

  const defaultFelix = path.resolve(
    ROOT,
    '..',
    'verifier',
    'target',
    'release',
    spec.felixExe,
  );
  const felixSrc = opts.felix ? path.resolve(opts.felix)
    : opts.forPackage ? buildForPackage() : defaultFelix;
  if (!fs.existsSync(felixSrc)) {
    throw new Error(
      `felix binary not found at ${felixSrc}. Build verifier in release mode or pass --felix <path>.`,
    );
  }

  if (opts.forPackage) checkPackageBinary(felixSrc, opts.target);

  if (opts.cleanOtherTargets && fs.existsSync(binRoot)) {
    for (const entry of fs.readdirSync(binRoot)) {
      if (entry !== opts.target) {
        fs.rmSync(path.join(binRoot, entry), { recursive: true, force: true });
        console.log(`[stage] Removed other target directory bin/${entry}`);
      }
    }
  }

  fs.mkdirSync(targetDir, { recursive: true });
  // Keep the verifier redistributable with its notices even when bin/<target>
  // is copied out of the extension. The extension has its own MIT license.
  const notices = [
    ['verifier/LICENSE', 'LICENSE'],
    ['THIRD_PARTY_NOTICES', 'THIRD_PARTY_NOTICES'],
  ];
  cleanStaleFiles(targetDir, [spec.felixExe, 'manifest.json', ...notices.map(([, name]) => name)]);
  for (const [source, name] of notices) {
    fs.copyFileSync(path.resolve(ROOT, '..', source), path.join(targetDir, name));
  }

  const felixDest = path.join(targetDir, spec.felixExe);
  if (path.resolve(felixSrc) !== path.resolve(felixDest)) {
    fs.copyFileSync(felixSrc, felixDest);
  }
  ensureExecBit(felixDest, spec.isWindows);
  const stat = fs.statSync(felixDest);
  const sha = sha256File(felixDest);
  console.log(
    `[stage] Staged ${spec.felixExe} (${(stat.size / (1024 * 1024)).toFixed(2)} MiB, sha256=${sha.slice(0, 12)}...)`,
  );

  // Smoke-test staged felix binary when target matches the current host.
  if (opts.target === `${process.platform}-${process.arch}`) {
    const versionOut = execFileSync(felixDest, ['--version'], {
      encoding: 'utf8',
      timeout: 15000,
    }).trim();
    const firstLine = versionOut.split(/\r?\n/)[0] || versionOut;
    console.log(`[stage] Verified ${spec.felixExe} --version -> ${firstLine}`);
  }

  const manifest = {
    target: opts.target,
    stagedAt: new Date().toISOString(),
    binaries: {
      felix: {
        file: spec.felixExe,
        sizeBytes: stat.size,
        sha256: sha,
      },
    },
  };

  const manifestPath = path.join(targetDir, 'manifest.json');
  fs.writeFileSync(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`, 'utf8');
  console.log(`[stage] Wrote ${path.relative(ROOT, manifestPath)}`);
}

try {
  main();
} catch (err) {
  console.error(`[stage] ERROR: ${err.message}`);
  process.exit(1);
}
