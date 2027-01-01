#!/usr/bin/env node
/**
 * Build & package a single-platform VSIX containing only bin/<target>/.
 *
 * Usage:
 *   node scripts/package-target.mjs --target win32-x64
 */

import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');

function main() {
  const args = process.argv.slice(2);
  if (args.includes('--help') || args.includes('-h')) {
    console.log('Usage: node scripts/package-target.mjs [--target <platform-arch>] [--felix <binary>]');
    console.log('Native packages build the verifier automatically. Supply a target binary for other platforms.');
    return;
  }
  let target = `${process.platform}-${process.arch}`;
  const stageArgs = ['scripts/stage-binaries.mjs', '--for-package', '--clean-other-targets'];

  for (let i = 0; i < args.length; i++) {
    if (args[i] === '--target' && args[i + 1]) {
      target = args[++i];
      stageArgs.push('--target', target);
    } else {
      stageArgs.push(args[i]);
    }
  }
  if (!stageArgs.includes('--target')) {
    stageArgs.push('--target', target);
  }

  fs.accessSync(path.join(ROOT, 'LICENSE'), fs.constants.R_OK);
  console.log(`[package] Target = ${target}`);
  execFileSync(process.execPath, stageArgs, { cwd: ROOT, stdio: 'inherit' });
  execFileSync(process.execPath, ['esbuild.mjs', '--production'], { cwd: ROOT, stdio: 'inherit' });

  const pkg = JSON.parse(fs.readFileSync(path.join(ROOT, 'package.json'), 'utf8'));
  const outName = `${pkg.name}-${pkg.version}-${target}.vsix`;
  // Node cannot execute a Windows .cmd through execFile. Keep all arguments
  // separate and use npm's JavaScript entry point, including under npm run.
  const npmBin = process.env.npm_execpath
    ? path.dirname(process.env.npm_execpath)
    : path.join(path.dirname(process.execPath), 'node_modules', 'npm', 'bin');
  const windows = process.platform === 'win32';
  const npxCmd = windows ? process.execPath : 'npx';
  const prefix = windows ? [path.join(npmBin, 'npx-cli.js')] : [];
  console.log(`[package] Packaging ${outName} via @vscode/vsce...`);
  execFileSync(
    npxCmd,
    [...prefix, '--yes', '@vscode/vsce@4.1.1', 'package', '--no-dependencies',
      '--target', target, '--allow-missing-repository', '-o', outName],
    {
      cwd: ROOT,
      stdio: 'inherit',
    },
  );
  console.log(`[package] Done: ${outName}`);
}

main();
