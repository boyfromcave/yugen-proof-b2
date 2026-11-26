// Runs the wasm32-wasip1 build of leafbench under Node's WASI.
//   node bench/run-wasi.mjs <leafbench args...>
// The vectors directory is mounted at /vectors.
import { readFile } from 'node:fs/promises';
import { WASI } from 'node:wasi';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
const root = path.join(path.dirname(fileURLToPath(import.meta.url)), '..');
const wasi = new WASI({
  version: 'preview1',
  args: ['leafbench', ...process.argv.slice(2)],
  env: { YUGEN_VECTORS: '/vectors', RAYON_NUM_THREADS: '1' },
  preopens: { '/vectors': path.join(root, 'vectors') },
});
const bytes = await readFile(path.join(root, 'target/wasm32-wasip1/release/examples/leafbench-cat1.wasm'));
const module = await WebAssembly.compile(bytes);
const instance = await WebAssembly.instantiate(module, wasi.getImportObject());
const t = Date.now();
wasi.start(instance);
console.log(`WASI wall ${(Date.now() - t) / 1000}s; node rss ${Math.round(process.memoryUsage().rss / 1048576)} MB; wasm memory ${Math.round(instance.exports.memory.buffer.byteLength / 1048576)} MB`);
