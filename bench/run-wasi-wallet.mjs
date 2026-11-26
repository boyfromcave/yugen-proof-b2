// Runs the wasm32-wasip1 build of walletbench under Node's WASI (one thread, no SIMD).
//   node bench/run-wasi-wallet.mjs <key dir> <walletbench args...>
// The vectors directory is mounted at /vectors and the key directory at /key (pass /key as
// the <dir> argument). "wasm memory" is the linear memory at exit, which never shrinks: the
// peak of the run.
import { readFile } from 'node:fs/promises';
import { WASI } from 'node:wasi';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
const root = path.join(path.dirname(fileURLToPath(import.meta.url)), '..');
const wasi = new WASI({
  version: 'preview1',
  args: ['walletbench', ...process.argv.slice(3)],
  env: { YUGEN_VECTORS: '/vectors', RAYON_NUM_THREADS: '1' },
  preopens: { '/vectors': path.join(root, 'vectors'), '/key': process.argv[2] },
});
const bytes = await readFile(path.join(root, 'target/wasm32-wasip1/release/examples/walletbench.wasm'));
const module = await WebAssembly.compile(bytes);
const instance = await WebAssembly.instantiate(module, wasi.getImportObject());
const t = Date.now();
wasi.start(instance);
console.log(`WASI wall ${(Date.now() - t) / 1000}s; node rss ${Math.round(process.memoryUsage().rss / 1048576)} MB; wasm memory ${Math.round(instance.exports.memory.buffer.byteLength / 1048576)} MB`);
