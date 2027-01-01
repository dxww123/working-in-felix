import * as esbuild from 'esbuild';

const production = process.argv.includes('--production');
const watch = process.argv.includes('--watch');

/** @type {import('esbuild').BuildOptions} */
const extensionBuildOptions = {
  entryPoints: ['src/extension.ts'],
  bundle: true,
  format: 'cjs',
  minify: production,
  sourcemap: !production,
  sourcesContent: false,
  platform: 'node',
  target: 'node20',
  outfile: 'dist/extension.js',
  external: ['vscode'],
  logLevel: 'info',
};

const formBuildOptions = {
  ...extensionBuildOptions,
  entryPoints: ['src/views/aiForm.ts'],
  platform: 'browser', format: 'iife', target: 'es2022',
  outfile: 'dist/aiForm.js',
};

async function main() {
  if (watch) {
    for (const options of [extensionBuildOptions,formBuildOptions]) {
      const ctx = await esbuild.context(options);
      await ctx.watch();
    }
    console.log('[esbuild] watching extension...');
    return;
  }
  await esbuild.build(extensionBuildOptions);
  await esbuild.build(formBuildOptions);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
