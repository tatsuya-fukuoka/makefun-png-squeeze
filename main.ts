// Lossless PNG squeeze encoder for png-squeeze-01.
// For each /input/<id>/image.png (a stored RGBA PNG) it writes the smallest PNG it finds to /output/<id>/image.png:
//   1. colour-type reduction: palette (+tRNS) when at most 256 colours, grey or grey+alpha, RGB (+tRNS colour key), RGBA;
//   2. filters: None and per-row brute force (palettes: None only), each screened by zlib level 6 (that stream kept
//      as the fallback answer);
//   3. the leader (and a near-tied runner-up) coded by deflate.ts, an optimal-parsing deflate, kept when smaller and
//      verified by inflating it back.
// Each instance runs in its own child process (bounded memory); a failed child is answered here by zlib alone.
// Deterministic: work is bounded by counts, never by the clock (a budget of work units sized for the 60 s wall).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { deflateSync, inflateSync } from 'node:zlib';
import { zlibOptimal } from './deflate.ts';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const VERBOSE = process.env.SQUEEZE_VERBOSE === '1';
function mem(tag: string): void {
  if (!VERBOSE) return;
  const g = (globalThis as any).gc; if (g) g();
  const m = process.memoryUsage();
  console.error(`    [mem ${tag}] rss ${(m.rss / 1048576).toFixed(0)} ab ${(m.arrayBuffers / 1048576).toFixed(0)} heap ${(m.heapUsed / 1048576).toFixed(0)}`);
}

// ---------- PNG container ----------
const CRC = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC[n] = c;
}
function crc32(b: Uint8Array, s: number, e: number): number {
  let c = -1;
  for (let i = s; i < e; i++) c = CRC[(c ^ b[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function writePng(chunks: [string, Uint8Array][]): Uint8Array {
  let size = 8;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const v = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [t, d] of chunks) {
    v.setUint32(at, d.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = t.charCodeAt(i);
    out.set(d, at + 8);
    v.setUint32(at + 8 + d.length, crc32(out, at + 4, at + 8 + d.length));
    at += 12 + d.length;
  }
  return out;
}

function ihdr(w: number, h: number, ct: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, w);
  v.setUint32(4, h);
  d[8] = 8;
  d[9] = ct;
  return d;
}

const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

/** Decode an 8-bit non-interlaced PNG to RGBA (handles every filter and colour type, though inputs are type 6). */
function readPng(buf: Uint8Array): { w: number; h: number; rgba: Uint8Array } {
  const v = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  let at = 8;
  let w = 0, h = 0, ct = 0;
  let plte: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  while (at < buf.length) {
    const len = v.getUint32(at);
    const type = String.fromCharCode(buf[at + 4], buf[at + 5], buf[at + 6], buf[at + 7]);
    const data = buf.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      w = v.getUint32(at + 8);
      h = v.getUint32(at + 12);
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported PNG (bit depth / interlace)');
      ct = data[9];
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    at += 12 + len;
  }
  const raw = inflateSync(Buffer.concat(idat));
  const bpp = CHANNELS[ct];
  const stride = w * bpp;
  const px = new Uint8Array(stride * h);
  for (let y = 0; y < h; y++) {
    const f = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const up = o - stride;
    if (f === 0 || (y === 0 && f === 2)) { px.set(raw.subarray(src, src + stride), o); continue; }
    if (f === 1 || (y === 0 && f === 4)) {
      for (let x = 0; x < bpp; x++) px[o + x] = raw[src + x];
      for (let x = bpp; x < stride; x++) px[o + x] = (raw[src + x] + px[o + x - bpp]) & 0xff;
    } else if (f === 2) {
      for (let x = 0; x < stride; x++) px[o + x] = (raw[src + x] + px[up + x]) & 0xff;
    } else if (f === 3) {
      for (let x = 0; x < bpp; x++) px[o + x] = (raw[src + x] + (y > 0 ? px[up + x] >> 1 : 0)) & 0xff;
      for (let x = bpp; x < stride; x++) px[o + x] = (raw[src + x] + ((px[o + x - bpp] + (y > 0 ? px[up + x] : 0)) >> 1)) & 0xff;
    } else if (f === 4) {
      for (let x = 0; x < bpp; x++) px[o + x] = (raw[src + x] + px[up + x]) & 0xff;
      for (let x = bpp; x < stride; x++) px[o + x] = (raw[src + x] + paeth(px[o + x - bpp], px[up + x], px[up + x - bpp])) & 0xff;
    } else throw new Error('bad filter type ' + f);
  }
  if (ct === 6) return { w, h, rgba: px };
  const rgba = new Uint8Array(w * h * 4);
  for (let i = 0; i < w * h; i++) {
    let r, g, b, a = 255;
    if (ct === 0) { r = g = b = px[i]; if (trns && trns.length >= 2 && px[i] === trns[1]) a = 0; }
    else if (ct === 4) { r = g = b = px[2 * i]; a = px[2 * i + 1]; }
    else if (ct === 2) {
      r = px[3 * i]; g = px[3 * i + 1]; b = px[3 * i + 2];
      if (trns && trns.length >= 6 && r === trns[1] && g === trns[3] && b === trns[5]) a = 0;
    } else {
      const k = px[i];
      r = plte![3 * k]; g = plte![3 * k + 1]; b = plte![3 * k + 2];
      if (trns && k < trns.length) a = trns[k];
    }
    rgba.set([r, g, b, a], 4 * i);
  }
  return { w, h, rgba };
}

// ---------- filters ----------
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

/** Filter row `y` of `px` with filter `t` into out[0..stride). */
function filterRow(t: number, px: Uint8Array, y: number, stride: number, bpp: number, out: Uint8Array): void {
  const o = y * stride;
  const up = o - stride;
  switch (t) {
    case 0:
      for (let x = 0; x < stride; x++) out[x] = px[o + x];
      break;
    case 1:
      for (let x = 0; x < bpp; x++) out[x] = px[o + x];
      for (let x = bpp; x < stride; x++) out[x] = (px[o + x] - px[o + x - bpp]) & 0xff;
      break;
    case 2:
      if (y === 0) for (let x = 0; x < stride; x++) out[x] = px[o + x];
      else for (let x = 0; x < stride; x++) out[x] = (px[o + x] - px[up + x]) & 0xff;
      break;
    case 3:
      if (y === 0) {
        for (let x = 0; x < bpp; x++) out[x] = px[o + x];
        for (let x = bpp; x < stride; x++) out[x] = (px[o + x] - (px[o + x - bpp] >> 1)) & 0xff;
      } else {
        for (let x = 0; x < bpp; x++) out[x] = (px[o + x] - (px[up + x] >> 1)) & 0xff;
        for (let x = bpp; x < stride; x++) out[x] = (px[o + x] - ((px[o + x - bpp] + px[up + x]) >> 1)) & 0xff;
      }
      break;
    case 4:
      if (y === 0) {
        for (let x = 0; x < bpp; x++) out[x] = px[o + x];
        for (let x = bpp; x < stride; x++) out[x] = (px[o + x] - px[o + x - bpp]) & 0xff;
      } else {
        for (let x = 0; x < bpp; x++) out[x] = (px[o + x] - px[up + x]) & 0xff;
        for (let x = bpp; x < stride; x++) {
          const a = px[o + x - bpp], b = px[up + x], c = px[up + x - bpp];
          const p = a + b - c;
          const pa = p > a ? p - a : a - p, pb = p > b ? p - b : b - p, pc = p > c ? p - c : c - p;
          const pr = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
          out[x] = (px[o + x] - pr) & 0xff;
        }
      }
      break;
  }
}

type Choice = number | 'brute';

/** Build raw (filter byte + filtered row) data with the given choice for every row. */
function buildRaw(px: Uint8Array, w: number, h: number, bpp: number, choice: Choice): Uint8Array {
  const stride = w * bpp;
  const raw = new Uint8Array(h * (stride + 1));
  const trial = [0, 1, 2, 3, 4].map(() => new Uint8Array(stride));
  const row = new Uint8Array(stride + 1);
  for (let y = 0; y < h; y++) {
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, px, y, stride, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let best = 0, bestCost = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, px, y, stride, bpp, trial[t]);
      // brute: deflate the row after the previous 32 KiB already chosen, keep the smallest
      const ctx = raw.subarray(Math.max(0, at - 32768), at);
      row[0] = t;
      row.set(trial[t], 1);
      const cost = deflateSync(row, ctx.length ? { level: 4, memLevel: 9, dictionary: ctx } : { level: 4, memLevel: 9 }).length;
      if (cost < bestCost) { bestCost = cost; best = t; }
    }
    raw[at] = best;
    raw.set(trial[best], at + 1);
  }
  return raw;
}

// ---------- colour forms ----------
interface Form {
  name: string;
  ct: number;
  bpp: number;
  px: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
}

function formsOf(rgba: Uint8Array, n: number): Form[] {
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map<number, number>();
  const firstSeen: number[] = [];
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else { counts.set(c, 1); firstSeen.push(c); }
      } else counts.set(c, k + 1);
    }
  }
  const forms: Form[] = [];
  const bytesOf = (c: number) => [c & 255, (c >>> 8) & 255, (c >>> 16) & 255, c >>> 24];

  if (!many && !grey) {
    const cols = firstSeen.slice();
    const alphaKey = (c: number) => (c >>> 24) === 255 ? 1 : 0;
    // unfiltered, a palette's order changes nothing (Huffman codes do not care which index is which), and filtered
    // palette data never beat unfiltered on the practice set after the optimal coder: one order, one filter
    const orders: [string, (a: number, b: number) => number][] = [
      ['count', (a, b) => counts.get(b)! - counts.get(a)! || a - b],
    ];
    for (const [name, cmp] of orders) {
      // transparent entries first so tRNS stays short
      const entries = cols.slice().sort((a, b) => alphaKey(a) - alphaKey(b) || cmp(a, b));
      const idx = new Map<number, number>();
      entries.forEach((c, i) => idx.set(c, i));
      const plte = new Uint8Array(entries.length * 3);
      let ntr = 0;
      entries.forEach((c, i) => {
        const b = bytesOf(c);
        plte[3 * i] = b[0]; plte[3 * i + 1] = b[1]; plte[3 * i + 2] = b[2];
        if (b[3] !== 255) ntr = i + 1;
      });
      const trns = ntr ? Uint8Array.from(entries.slice(0, ntr), (c) => c >>> 24) : null;
      const px = new Uint8Array(n);
      for (let i = 0; i < n; i++) px[i] = idx.get(u32[i])!;
      forms.push({ name: 'pal-' + name, ct: 3, bpp: 1, px, plte, trns });
    }
  }
  // a palette of a non-grey image takes a third of RGB's bytes or less: the channel forms cannot win
  if (forms.length) return forms;

  // tRNS colour key: every non-opaque pixel is alpha 0 with the same colour, used by no opaque pixel
  let key = -1;
  if (!opaque) {
    let ok = true;
    for (let i = 0, d = 0; i < n && ok; i++, d += 4) {
      const a = rgba[d + 3];
      if (a === 255) continue;
      const c = u32[i] & 0xffffff;
      if (a !== 0 || (key !== -1 && key !== c)) ok = false;
      else key = c;
    }
    if (ok) for (let i = 0; i < n; i++) if (rgba[4 * i + 3] === 255 && (u32[i] & 0xffffff) === key) { ok = false; break; }
    if (!ok) key = -1;
  }

  const kb = bytesOf(key);
  if (grey) {
    const ct = opaque || key !== -1 ? 0 : 4;
    const ch = ct === 0 ? 1 : 2;
    const px = new Uint8Array(n * ch);
    for (let i = 0; i < n; i++) {
      px[i * ch] = rgba[4 * i];
      if (ch === 2) px[i * ch + 1] = rgba[4 * i + 3];
    }
    forms.push({ name: ct === 0 ? 'grey' : 'greyA', ct, bpp: ch, px, plte: null, trns: key !== -1 ? Uint8Array.of(0, kb[0]) : null });
  } else if (opaque || key !== -1) {
    const px = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) { px[3 * i] = rgba[4 * i]; px[3 * i + 1] = rgba[4 * i + 1]; px[3 * i + 2] = rgba[4 * i + 2]; }
    forms.push({ name: 'rgb', ct: 2, bpp: 3, px, plte: null, trns: key !== -1 ? Uint8Array.of(0, kb[0], 0, kb[1], 0, kb[2]) : null });
  } else {
    forms.push({ name: 'rgba', ct: 6, bpp: 4, px: rgba, plte: null, trns: null });
  }
  return forms;
}

// ---------- search ----------
const chunkOverhead = (f: Form) => (f.plte ? 12 + f.plte.length : 0) + (f.trns ? 12 + f.trns.length : 0);

const OPT = { maxChain: 32, maxChain2: 32, long: 8, iterations: 10, splitStep: 1024 };
/** Parse iterations every leader gets whatever the budget: the first two carry most of the optimal coder's gain. */
const MIN_ITERATIONS = 2;
/**
 * Work budget for the optimal coder over the whole set, in units of raw bytes x (iterations + 4) (the match search
 * costs about four parse iterations). Work is counted, never timed, so two runs write the same bytes. It is shared
 * out per raw byte (see squeeze). The practice set's leaders hold 16.6M raw bytes, so the floor alone costs about
 * 100M units; 108M keeps a single-CPU run of all eight near 25 seconds on the development machine, well inside the
 * 60-second wall on a slower grader CPU, for about 7,000 points less than the old 260M budget.
 */
const TOTAL_UNITS = 108_000_000;
/** How close (as a fraction of the leader's zlib size) a runner-up must be to get the optimal coder too. */
const NEAR = 0.005;
/** The same for large inputs (RGB, RGBA), where each run of the optimal coder costs three to four times as much. */
const NEAR_LARGE = 0.0015;

function pngFor(form: Form, w: number, h: number, idat: Uint8Array): Uint8Array {
  const chunks: [string, Uint8Array][] = [['IHDR', ihdr(w, h, form.ct)]];
  if (form.plte) chunks.push(['PLTE', form.plte]);
  if (form.trns) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat], ['IEND', new Uint8Array(0)]);
  return writePng(chunks);
}

function sameBytes(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

/** What is left of the budget when an instance starts: units and the number of instances after this one. */
interface Budget { remaining: number; later: number }

/** Squeeze one image (null budget: zlib only). Returns the PNG and the units used. */
function squeeze(rgba: Uint8Array, w: number, h: number, budget: Budget | null): { png: Uint8Array; units: number } {
  const forms = formsOf(rgba, w * h);
  // stage 1: screen every form x filter choice with zlib at level 6 (its stream kept as a fallback)
  type Cand = { form: Form; choice: Choice; raw: Uint8Array; z: Uint8Array; est: number };
  const cands: Cand[] = [];
  for (const form of forms) {
    // After the optimal coder only None or brute force ever won on the practice set (Paeth, minimum-sum and
    // distinct-pairs never did), so those two are all that is screened.
    const choices: Choice[] = form.ct === 3 ? [0] : [0, 'brute'];
    for (const choice of choices) {
      const raw = buildRaw(form.px, w, h, form.bpp, choice);
      const z = new Uint8Array(deflateSync(raw, { level: 6, memLevel: 9 }));
      const est = z.length + chunkOverhead(form);
      cands.push({ form, choice, raw, z, est });
      cands.sort((a, b) => a.est - b.est);
      if (cands.length > 2) cands.length = 2; // keep memory bounded
      if (VERBOSE) console.error(`  ${form.name} ${choice}: ${est}`);
    }
  }
  mem('screen');
  cands.sort((a, b) => a.est - b.est);
  let best = pngFor(cands[0].form, w, h, cands[0].z);
  let bestTag = `${cands[0].form.name}/${cands[0].choice}/z6`;
  // stage 2: the optimal-parsing deflate on the best few
  // the leader, and any runner-up whose zlib size is within NEAR of it (zlib's ranking is not the optimal coder's)
  let topk = 0;
  let units = 0;
  const bytes = cands[0].raw.length;
  // this instance's share, assuming each later instance's leader is the largest any can be (RGBA): early instances
  // stay near the floor and whatever that leaves goes to the last ones
  const largest = h * (w * 4 + 1);
  const allowance = budget === null ? 0 : Math.max(0, Math.floor(budget.remaining * bytes / (bytes + budget.later * largest)));
  if (budget !== null) {
    topk = 1;
    const near = cands[0].raw.length <= 1_000_000 ? NEAR : NEAR_LARGE;
    while (topk < cands.length && cands[topk].est <= cands[0].est * (1 + near)) topk++;
  }
  cands.length = Math.min(cands.length, topk); // free the losers' buffers
  for (let r = 0; r < topk; r++) {
    const c = cands[r];
    // what is left, split evenly over the candidates still to code; a runner-up only if its share pays the floor
    const share = Math.floor((allowance - units) / (topk - r));
    if (r > 0 && share < c.raw.length * (MIN_ITERATIONS + 4)) break;
    const iterations = Math.max(MIN_ITERATIONS, Math.min(OPT.iterations, Math.floor(share / c.raw.length) - 4));
    units += c.raw.length * (iterations + 4);
    const z = zlibOptimal(c.raw, { ...OPT, iterations });
    mem('opt');
    if (!sameBytes(inflateSync(z), c.raw)) continue; // never trust it unchecked: the zlib stream stays
    const png = pngFor(c.form, w, h, z);
    if (VERBOSE) console.error(`  opt ${c.form.name}/${c.choice}: ${png.length}`);
    if (png.length < best.length) { best = png; bestTag = `${c.form.name}/${c.choice}/opt`; }
  }
  if (VERBOSE) console.error(`  -> ${bestTag} ${best.length} units ${(units / 1e6).toFixed(1)}M`);
  return { png: best, units };
}

/** Answer one instance (null budget: zlib only). Returns the units used. */
function answer(id: string, budget: Budget | null): number {
  const src = new Uint8Array(readFileSync(join(IN, id, 'image.png')));
  const { w, h, rgba } = readPng(src);
  mem('decoded');
  const r = squeeze(rgba, w, h, budget);
  let png = r.png;
  // safety net: decode our own output; fall back to a plain RGBA encoding if anything is off
  const back = readPng(png);
  if (back.w !== w || back.h !== h || !sameBytes(back.rgba, rgba)) {
    const raw = buildRaw(rgba, w, h, 4, 4);
    png = writePng([['IHDR', ihdr(w, h, 6)], ['IDAT', new Uint8Array(deflateSync(raw, { level: 9 }))], ['IEND', new Uint8Array(0)]]);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'image.png'), png);
  if (VERBOSE) console.error(`${id}: ${png.length} maxRSS ${(process.resourceUsage().maxRSS / 1024).toFixed(0)}MB`);
  return r.units;
}

if (process.argv[2] !== undefined) {
  // child: one instance, its budget from the parent; report the units used on stdout
  const used = answer(process.argv[2], { remaining: Number(process.argv[3]), later: Number(process.argv[4]) });
  process.stdout.write(`UNITS ${used}\n`);
} else {
  // Each instance in a fresh child process, so one image's memory never adds to the next one's peak. A child that
  // fails for any reason leaves its instance to this process, answered by the zlib-only path.
  const ids = readdirSync(IN).sort();
  let remaining = TOTAL_UNITS;
  ids.forEach((id, k) => {
    const later = ids.length - 1 - k;
    const args = [fileURLToPath(import.meta.url), id, String(Math.max(0, remaining)), String(later)];
    const r = spawnSync(process.execPath, [...process.execArgv, ...args], { stdio: ['ignore', 'pipe', 'inherit'] });
    const m = /UNITS (\d+)/.exec(r.stdout?.toString() ?? '');
    if (r.status !== 0 || !m) {
      if (VERBOSE) console.error(`${id}: child failed (${r.status} ${r.signal}), zlib fallback`);
      answer(id, null);
      remaining -= Math.floor(remaining / (later + 1)); // whatever it spent before failing, charge it a share
    } else remaining -= Number(m[1]);
  });
}
