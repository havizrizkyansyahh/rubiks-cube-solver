import{readFileSync}from"fs";import{brotliDecompressSync}from"zlib";
const b=brotliDecompressSync(readFileSync(new URL("a",import.meta.url))),n=b.readUInt32LE();
globalThis.W=b.subarray(n+4);
await import("data:text/javascript,"+encodeURIComponent(b.subarray(4,n+4)))
