// An optimal-parsing deflate (RFC 1951) in a zlib wrapper (RFC 1950), in the manner of zopfli but written from scratch
// for this entry: a match cache from exact 3-byte hash chains, a shortest-path parse under a cost model re-estimated
// from the previous parse a few times, recursive block splitting on the resulting symbols and dynamic Huffman blocks
// with length-limited codes. Deterministic: every bound is a count.

// ---------- deflate tables ----------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

const LEN_SYM = new Uint16Array(259); // length -> litlen symbol index (0..28)
for (let s = 0; s < 29; s++) for (let l = LEN_BASE[s]; l < (s === 28 ? 259 : LEN_BASE[s + 1]); l++) LEN_SYM[l] = s;
LEN_SYM[258] = 28;
const DIST_SYM = new Uint8Array(32769);
for (let s = 0; s < 30; s++) for (let d = DIST_BASE[s]; d < (s === 29 ? 32769 : DIST_BASE[s + 1]); d++) DIST_SYM[d] = s;

const WINDOW = 32768;
const LONG_BITS = 20;
const FULL = 64;
const TAIL = 8;
const MAX_MATCH = 258;
const NL = 286; // litlen symbols
const ND = 30; // distance symbols

// ---------- Huffman code lengths (Moffat-Katajainen, then limited by the miniz Kraft fix) ----------
/** Code lengths for `freq` (zero-frequency symbols get 0), at most `limit` bits; at least two symbols are coded. */
const KEYS = new Float64Array(512);
export function codeLengths(freq: ArrayLike<number>, limit: number): Uint8Array {
  const n = freq.length;
  const out = new Uint8Array(n);
  // the used symbols by frequency, then index: one key each (freq x 512 + symbol) for a native numeric sort
  let m = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) KEYS[m++] = freq[i] * 512 + i;
  if (m === 0) { out[0] = 1; out[1] = 1; return out; }
  if (m === 1) { const s0 = KEYS[0] % 512; out[s0] = 1; out[s0 === 0 ? 1 : 0] = 1; return out; }
  const keys = KEYS.subarray(0, m).sort();
  const syms = new Int32Array(m);
  const A = new Int32Array(m);
  for (let i = 0; i < m; i++) { syms[i] = keys[i] % 512; A[i] = (keys[i] - syms[i]) / 512; }
  // in-place minimum-redundancy code lengths
  A[0] += A[1];
  let root = 0, leaf = 2;
  for (let next = 1; next < m - 1; next++) {
    if (leaf >= m || A[root] < A[leaf]) { A[next] = A[root]; A[root++] = next; } else A[next] = A[leaf++];
    if (leaf >= m || (root < next && A[root] < A[leaf])) { A[next] += A[root]; A[root++] = next; } else A[next] += A[leaf++];
  }
  A[m - 2] = 0;
  for (let next = m - 3; next >= 0; next--) A[next] = A[A[next]] + 1;
  let avbl = 1, used = 0, dpth = 0;
  root = m - 2;
  let next = m - 1;
  while (avbl > 0) {
    while (root >= 0 && A[root] === dpth) { used++; root--; }
    while (avbl > used) { A[next--] = dpth; avbl--; }
    avbl = 2 * used; dpth++; used = 0;
  }
  // A[i] is now the length of the i-th lightest symbol (non-increasing in i). Limit them.
  const count = new Int32Array(Math.max(limit, m) + 2);
  for (let i = 0; i < m; i++) count[A[i]]++;
  let maxLen = 0;
  for (let l = count.length - 1; l > 0; l--) if (count[l]) { maxLen = l; break; }
  if (maxLen > limit) {
    for (let l = limit + 1; l < count.length; l++) { count[limit] += count[l]; count[l] = 0; }
    let total = 0;
    for (let l = limit; l > 0; l--) total += count[l] << (limit - l);
    while (total !== 1 << limit) {
      count[limit]--;
      for (let l = limit - 1; l > 0; l--) if (count[l]) { count[l]--; count[l + 1] += 2; break; }
      total--;
    }
  }
  // longest lengths to the lightest symbols
  let k = 0;
  for (let l = limit > maxLen ? maxLen : limit; l > 0; l--) for (let c = count[l]; c > 0; c--) out[syms[k++]] = l;
  return out;
}

/** Canonical codes for lengths, bit-reversed for an LSB-first writer. */
function canonical(lens: Uint8Array): Uint16Array {
  const blCount = new Uint16Array(16);
  for (const l of lens) if (l) blCount[l]++;
  const nextCode = new Uint16Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Uint16Array(lens.length);
  for (let i = 0; i < lens.length; i++) {
    const l = lens[i];
    if (!l) continue;
    let c = nextCode[l]++;
    let r = 0;
    for (let j = 0; j < l; j++) { r = (r << 1) | (c & 1); c >>= 1; }
    codes[i] = r;
  }
  return codes;
}

// ---------- block header (code-length RLE) ----------
interface Header { hlit: number; hdist: number; hclen: number; clLens: Uint8Array; rle: number[]; bits: number }

function buildHeader(ll: Uint8Array, dl: Uint8Array): Header {
  let hlit = NL;
  while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
  let hdist = ND;
  while (hdist > 1 && dl[hdist - 1] === 0) hdist--;
  const seq: number[] = [];
  for (let i = 0; i < hlit; i++) seq.push(ll[i]);
  for (let i = 0; i < hdist; i++) seq.push(dl[i]);
  const rle: number[] = []; // pairs (symbol, extra value)
  for (let i = 0; i < seq.length;) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    i += run;
    if (v === 0) {
      while (run >= 11) { const r = Math.min(run, 138); rle.push(18, r - 11); run -= r; }
      if (run >= 3) { rle.push(17, run - 3); run = 0; }
      while (run-- > 0) rle.push(0, 0);
    } else {
      rle.push(v, 0);
      run--;
      while (run >= 3) { const r = Math.min(run, 6); rle.push(16, r - 3); run -= r; }
      while (run-- > 0) rle.push(v, 0);
    }
  }
  const clFreq = new Int32Array(19);
  for (let i = 0; i < rle.length; i += 2) clFreq[rle[i]]++;
  const clLens = codeLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  let bits = 5 + 5 + 4 + 3 * hclen;
  for (let i = 0; i < rle.length; i += 2) {
    const s = rle[i];
    bits += clLens[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0);
  }
  return { hlit, hdist, hclen, clLens, rle, bits };
}

/** Bits a dynamic block of these histograms takes (header included, the 3-bit block header too). */
function blockBits(lf: Int32Array, df: Int32Array): number {
  const ll = codeLengths(lf, 15);
  const dl = codeLengths(df, 15);
  let bits = 3 + buildHeader(ll, dl).bits;
  for (let i = 0; i < NL; i++) if (lf[i]) bits += lf[i] * (ll[i] + (i > 256 ? LEN_EXTRA[i - 257] : 0));
  for (let i = 0; i < ND; i++) if (df[i]) bits += df[i] * (dl[i] + DIST_EXTRA[i]);
  return bits;
}

// ---------- bit writer ----------
class Bits {
  buf: Uint8Array;
  pos = 0;
  acc = 0;
  n = 0;
  constructor(cap: number) { this.buf = new Uint8Array(cap); }
  put(v: number, nb: number): void {
    this.acc |= v << this.n;
    this.n += nb;
    while (this.n >= 8) {
      if (this.pos >= this.buf.length) { const b = new Uint8Array(this.buf.length * 2); b.set(this.buf); this.buf = b; }
      this.buf[this.pos++] = this.acc & 255;
      this.acc >>>= 8;
      this.n -= 8;
    }
  }
  flush(): void { if (this.n > 0) this.put(0, 8 - this.n); }
}

// ---------- match cache ----------
interface Cache {
  off: Int32Array; // pairs of position i are pairs[off[i] .. off[i+1])
  pairs: Uint32Array; // (len << 16) | dist, ascending len
  run: Uint8Array; // 1: in a long run, relax only the one (max) match
}

/** Buffers reused from one call to the next (sized to the largest input so far), so memory stays bounded. */
const HEAD_BITS = 20;
let WS: { cap: number; parse: { lens: Uint16Array; dists: Uint16Array }[]; head: Int32Array; head2: Int32Array; prev: Int32Array; prev2: Int32Array; off: Int32Array; run: Uint8Array; pairs: Uint32Array; cost: Float64Array; bl: Uint16Array; bd: Uint16Array } | null = null;
function workspace(n: number) {
  if (WS === null || WS.cap < n) {
    WS = null;
    WS = {
      cap: n,
      parse: [0, 1].map(() => ({ lens: new Uint16Array(n), dists: new Uint16Array(n) })),
      head: new Int32Array(1 << HEAD_BITS), head2: new Int32Array(1 << LONG_BITS),
      prev: new Int32Array(n), prev2: new Int32Array(n), off: new Int32Array(n + 1), run: new Uint8Array(n),
      pairs: new Uint32Array(Math.max(1024, Math.floor(n * 1.5))),
      cost: new Float64Array(n + 1), bl: new Uint16Array(n + 1), bd: new Uint16Array(n + 1),
    };
  }
  return WS;
}

function findMatches(data: Uint8Array, maxChain: number, maxChain2: number, LONG: number): Cache {
  const n = data.length;
  const ws = workspace(n);
  const head = ws.head.fill(-1);
  const prev = ws.prev;
  const off = ws.off;
  let pairs = ws.pairs;
  let np = 0;
  const run = ws.run.fill(0, 0, n);
  const push = (v: number) => {
    if (np >= pairs.length) { const p = new Uint32Array(Math.floor(pairs.length * 1.5)); p.set(pairs); pairs = p; ws.pairs = p; }
    pairs[np++] = v;
  };
  const head2 = ws.head2.fill(-1);
  const prev2 = ws.prev2;
  const aD = new Int32Array(MAX_MATCH + 1), aL = new Int32Array(MAX_MATCH + 1);
  const bD = new Int32Array(MAX_MATCH + 1), bL = new Int32Array(MAX_MATCH + 1);
  let runDist = 0, runEnd = 0; // data[k] === data[k - runDist] for k in [.., runEnd)
  for (let i = 0; i < n; i++) {
    off[i] = np;
    if (i + 3 > n) continue;
    const h = Math.imul((data[i] << 16) | (data[i + 1] << 8) | data[i + 2], 0x9e3779b1) >>> (32 - HEAD_BITS);
    const maxLen = Math.min(MAX_MATCH, n - i);
    if (runDist) {
      while (runEnd < n && runEnd < i + MAX_MATCH && data[runEnd] === data[runEnd - runDist]) runEnd++;
      if (runEnd - i >= MAX_MATCH) {
        // a nearer distance that also matches the full length is cheaper: switch to it
        let cand = head[h];
        let chain = maxChain;
        while (cand >= 0 && i - cand < runDist && chain-- > 0) {
          if (data[cand + MAX_MATCH - 1] === data[i + MAX_MATCH - 1]) {
            let l = 0;
            while (l < MAX_MATCH && data[cand + l] === data[i + l]) l++;
            if (l === MAX_MATCH) { runDist = i - cand; runEnd = i + MAX_MATCH; break; }
          }
          cand = prev[cand];
        }
        push((MAX_MATCH << 16) | runDist);
        run[i] = 1;
        prev[i] = head[h];
        head[h] = i;
        if (i + LONG <= n) {
          let h2 = 0;
          for (let k = 0; k < LONG; k++) h2 = Math.imul(h2 ^ data[i + k], 0x9e3779b1);
          h2 = h2 >>> (32 - LONG_BITS);
          prev2[i] = head2[h2];
          head2[h2] = i;
        }
        continue;
      }
      runDist = 0;
    }
    // chain A: every position with the same first 3 bytes, nearest first
    let na = 0;
    let best = 2;
    let cand = head[h];
    let chain = maxChain;
    while (cand >= 0 && i - cand <= WINDOW && chain-- > 0) {
      if (data[cand + best] === data[i + best]) {
        let l = 0;
        while (l < maxLen && data[cand + l] === data[i + l]) l++;
        if (l > best) {
          best = l;
          aD[na] = i - cand; aL[na++] = l;
          if (l >= maxLen) break;
        }
      }
      cand = prev[cand];
    }
    prev[i] = head[h];
    head[h] = i;
    // chain B: positions with the same first LONG bytes (hashed), to reach long matches past crowded short ones
    let nb = 0;
    if (i + LONG <= n) {
      let h2 = 0;
      for (let k = 0; k < LONG; k++) h2 = Math.imul(h2 ^ data[i + k], 0x9e3779b1);
      h2 = h2 >>> (32 - LONG_BITS);
      if (best < maxLen) {
        let bb = Math.max(best, LONG - 1);
        cand = head2[h2];
        chain = maxChain2;
        while (cand >= 0 && i - cand <= WINDOW && chain-- > 0) {
          if (data[cand + bb] === data[i + bb]) {
            let l = 0;
            while (l < maxLen && data[cand + l] === data[i + l]) l++;
            if (l > bb) {
              bb = l;
              bD[nb] = i - cand; bL[nb++] = l;
              if (l >= maxLen) break;
            }
          }
          cand = prev2[cand];
        }
      }
      prev2[i] = head2[h2];
      head2[h2] = i;
    }
    // merge the two boundary lists by distance, keeping strictly growing lengths
    let ia = 0, ib = 0, top = 2, bestDist = 0;
    while (ia < na || ib < nb) {
      let d, l;
      if (ib >= nb || (ia < na && aD[ia] <= bD[ib])) { d = aD[ia]; l = aL[ia++]; } else { d = bD[ib]; l = bL[ib++]; }
      if (l > top) { top = l; bestDist = d; push((l << 16) | d); }
    }
    if (top === MAX_MATCH) { runDist = bestDist; runEnd = i + MAX_MATCH; }
  }
  off[n] = np;
  return { off, pairs: pairs.subarray(0, np), run };
}

// ---------- parsing ----------
interface Parse { lens: Uint16Array; dists: Uint16Array; count: number } // lens 0 = literal (value in dists)

const T_LIT = new Float64Array(256), T_LEN = new Float64Array(259), T_DIST = new Float64Array(32769);
const T_LE = new Float64Array(NL), T_DE = new Float64Array(ND);
/** Fill the shared cost tables (bits per literal, per length, per distance) from a model's frequencies. */
function costTables(lf: Float64Array, df: Float64Array): void {
  let t = 0;
  for (let i = 0; i < NL; i++) t += lf[i];
  for (let i = 0; i < NL; i++) T_LE[i] = Math.log2(t / lf[i]);
  t = 0;
  for (let i = 0; i < ND; i++) t += df[i];
  for (let i = 0; i < ND; i++) T_DE[i] = Math.log2(t / df[i]);
  for (let i = 0; i < 256; i++) T_LIT[i] = T_LE[i];
  for (let l = 3; l <= 258; l++) { const s = LEN_SYM[l]; T_LEN[l] = T_LE[257 + s] + LEN_EXTRA[s]; }
  for (let d = 1; d <= 32768; d++) { const s = DIST_SYM[d]; T_DIST[d] = T_DE[s] + DIST_EXTRA[s]; }
}

interface Model { start: number; lf: Float64Array; df: Float64Array } // from data position `start` on

function optimalParse(data: Uint8Array, c: Cache, models: Model[], ws: { cost: Float64Array; bl: Uint16Array; bd: Uint16Array }, out: { lens: Uint16Array; dists: Uint16Array }): Parse {
  const n = data.length;
  const { cost, bl, bd } = ws;
  cost.fill(Infinity);
  cost[0] = 0;
  const { off, pairs, run } = c;
  let mi = 0;
  costTables(models[0].lf, models[0].df);
  const lit = T_LIT, lenC = T_LEN, distC = T_DIST;
  let nextStart = models.length > 1 ? models[1].start : n + 1;
  for (let i = 0; i < n; i++) {
    if (i >= nextStart) {
      mi++;
      costTables(models[mi].lf, models[mi].df);
      nextStart = mi + 1 < models.length ? models[mi + 1].start : n + 1;
    }
    const ci = cost[i];
    const cl = ci + lit[data[i]];
    if (cl < cost[i + 1]) { cost[i + 1] = cl; bl[i + 1] = 0; bd[i + 1] = data[i]; }
    const a = off[i], b = off[i + 1];
    if (a === b) continue;
    if (run[i]) {
      const p = pairs[a], L = p >>> 16, d = p & 0xffff;
      const cm = ci + lenC[L] + distC[d];
      if (cm < cost[i + L]) { cost[i + L] = cm; bl[i + L] = L; bd[i + L] = d; }
      continue;
    }
    let from = 3;
    for (let k = a; k < b; k++) {
      const p = pairs[k], L = p >>> 16, d = p & 0xffff;
      const base = ci + distC[d];
      // every length up to FULL, then only the few longest of each distance (the rest rarely pay)
      const cut = L - TAIL > FULL ? L - TAIL : L;
      const e1 = cut < FULL ? cut : L - TAIL > FULL ? FULL : L;
      for (let l = from; l <= e1; l++) {
        const cm = base + lenC[l];
        if (cm < cost[i + l]) { cost[i + l] = cm; bl[i + l] = l; bd[i + l] = d; }
      }
      for (let l = Math.max(e1 + 1, L - TAIL + 1, from); l <= L; l++) {
        const cm = base + lenC[l];
        if (cm < cost[i + l]) { cost[i + l] = cm; bl[i + l] = l; bd[i + l] = d; }
      }
      from = L + 1;
    }
  }
  // backtrack
  let count = 0;
  for (let i = n; i > 0; i -= bl[i] || 1) count++;
  const lens = out.lens.subarray(0, count), dists = out.dists.subarray(0, count);
  let k = count;
  for (let i = n; i > 0;) {
    const l = bl[i];
    k--;
    lens[k] = l;
    dists[k] = bd[i];
    i -= l || 1;
  }
  return { lens, dists, count };
}

function histograms(p: Parse, s: number, e: number, lf: Int32Array, df: Int32Array): void {
  lf.fill(0);
  df.fill(0);
  for (let i = s; i < e; i++) {
    const l = p.lens[i];
    if (l === 0) lf[p.dists[i]]++;
    else { lf[257 + LEN_SYM[l]]++; df[DIST_SYM[p.dists[i]]]++; }
  }
  lf[256]++;
}

function smoothedModel(lf: Int32Array, df: Int32Array): { lf: Float64Array; df: Float64Array } {
  const a = new Float64Array(NL), b = new Float64Array(ND);
  for (let i = 0; i < NL; i++) a[i] = lf[i] + 0.25;
  for (let i = 0; i < ND; i++) b[i] = df[i] + 0.25;
  return { lf: a, df: b };
}

/** Recursive block splitting at candidate points every `step` symbols: [start, end) symbol ranges. */
function splitBlocks(p: Parse, step: number): number[] {
  const K = Math.ceil(p.count / step);
  // prefix histograms at candidate points
  const pl = new Int32Array((K + 1) * NL), pd = new Int32Array((K + 1) * ND);
  for (let k = 0; k < K; k++) {
    pl.copyWithin((k + 1) * NL, k * NL, (k + 1) * NL);
    pd.copyWithin((k + 1) * ND, k * ND, (k + 1) * ND);
    const e = Math.min(p.count, (k + 1) * step);
    for (let i = k * step; i < e; i++) {
      const l = p.lens[i];
      if (l === 0) pl[(k + 1) * NL + p.dists[i]]++;
      else { pl[(k + 1) * NL + 257 + LEN_SYM[l]]++; pd[(k + 1) * ND + DIST_SYM[p.dists[i]]]++; }
    }
  }
  const lf = new Int32Array(NL), df = new Int32Array(ND);
  const rangeBits = (a: number, b: number) => {
    for (let i = 0; i < NL; i++) lf[i] = pl[b * NL + i] - pl[a * NL + i];
    for (let i = 0; i < ND; i++) df[i] = pd[b * ND + i] - pd[a * ND + i];
    lf[256]++;
    return blockBits(lf, df);
  };
  const cuts: number[] = [];
  const stack: [number, number, number][] = [[0, K, rangeBits(0, K)]];
  while (stack.length) {
    const [a, b, whole] = stack.pop()!;
    if (b - a < 2) continue;
    let bestK = -1, bestBits = whole, bl = 0, br = 0;
    for (let k = a + 1; k < b; k++) {
      const l = rangeBits(a, k), r = rangeBits(k, b);
      if (l + r < bestBits) { bestBits = l + r; bestK = k; bl = l; br = r; }
    }
    if (bestK < 0 || whole - bestBits < 64) continue;
    cuts.push(bestK);
    stack.push([a, bestK, bl], [bestK, b, br]);
  }
  cuts.sort((x, y) => x - y);
  const bounds = [0, ...cuts.map((k) => Math.min(p.count, k * step)), p.count];
  return bounds;
}

function writeBlock(w: Bits, p: Parse, s: number, e: number, last: boolean): void {
  const lf = new Int32Array(NL), df = new Int32Array(ND);
  histograms(p, s, e, lf, df);
  const ll = codeLengths(lf, 15), dl = codeLengths(df, 15);
  const hd = buildHeader(ll, dl);
  const lc = canonical(ll), dc = canonical(dl), cc = canonical(hd.clLens);
  w.put(last ? 1 : 0, 1);
  w.put(2, 2);
  w.put(hd.hlit - 257, 5);
  w.put(hd.hdist - 1, 5);
  w.put(hd.hclen - 4, 4);
  for (let i = 0; i < hd.hclen; i++) w.put(hd.clLens[CL_ORDER[i]], 3);
  for (let i = 0; i < hd.rle.length; i += 2) {
    const sym = hd.rle[i];
    w.put(cc[sym], hd.clLens[sym]);
    if (sym === 16) w.put(hd.rle[i + 1], 2);
    else if (sym === 17) w.put(hd.rle[i + 1], 3);
    else if (sym === 18) w.put(hd.rle[i + 1], 7);
  }
  for (let i = s; i < e; i++) {
    const l = p.lens[i];
    if (l === 0) { const v = p.dists[i]; w.put(lc[v], ll[v]); continue; }
    const ls = LEN_SYM[l];
    w.put(lc[257 + ls], ll[257 + ls]);
    if (LEN_EXTRA[ls]) w.put(l - LEN_BASE[ls], LEN_EXTRA[ls]);
    const d = p.dists[i], ds = DIST_SYM[d];
    w.put(dc[ds], dl[ds]);
    if (DIST_EXTRA[ds]) w.put(d - DIST_BASE[ds], DIST_EXTRA[ds]);
  }
  w.put(lc[256], ll[256]);
}

function adler32(b: Uint8Array): number {
  let a = 1, s = 0;
  for (let i = 0; i < b.length;) {
    const e = Math.min(b.length, i + 5552);
    for (; i < e; i++) { a += b[i]; s += a; }
    a %= 65521; s %= 65521;
  }
  return ((s << 16) | a) >>> 0;
}

export interface Options { maxChain: number; maxChain2: number; long: number; iterations: number; splitStep: number }

/** A zlib stream of `data` by optimal parsing. */
export function zlibOptimal(data: Uint8Array, o: Options): Uint8Array {
  const n = data.length;
  const cache = findMatches(data, o.maxChain, o.maxChain2, o.long);
  const ws = workspace(n);
  // initial model: greedy longest-match statistics
  const lf = new Int32Array(NL), df = new Int32Array(ND);
  for (let i = 0; i < n;) {
    const a = cache.off[i], b = cache.off[i + 1];
    if (a === b) { lf[data[i]]++; i++; continue; }
    const p = cache.pairs[b - 1], L = p >>> 16;
    lf[257 + LEN_SYM[L]]++;
    df[DIST_SYM[p & 0xffff]]++;
    i += L;
  }
  lf[256]++;
  let best: Parse | null = null;
  let bestBounds: number[] = [];
  let bestBits = Infinity;
  let stale = 0;
  let models: Model[] = [{ start: 0, ...smoothedModel(lf, df) }];
  for (let it = 0; it < o.iterations; it++) {
    const slot = best !== null && best.lens.buffer === ws.parse[0].lens.buffer ? ws.parse[1] : ws.parse[0];
    const p = optimalParse(data, cache, models, ws, slot);
    const bounds = splitBlocks(p, o.splitStep);
    // the real cost of this parse: its blocks' bits; and the next model: each block's own statistics
    let bits = 0;
    const next: Model[] = [];
    let pos = 0, sym = 0;
    for (let k = 0; k + 1 < bounds.length; k++) {
      for (; sym < bounds[k]; sym++) pos += p.lens[sym] || 1;
      histograms(p, bounds[k], bounds[k + 1], lf, df);
      bits += blockBits(lf, df);
      next.push({ start: pos, ...smoothedModel(lf, df) });
    }
    if (bits < bestBits) { bestBits = bits; best = p; bestBounds = bounds; stale = 0; }
    else if (++stale >= 2) break; // converged: two passes without a gain
    models = next;
  }
  const p = best!;
  const bounds = bestBounds;
  const w = new Bits(Math.max(1024, bestBits >>> 2));
  w.put(0x78, 8);
  w.put(0xda, 8);
  for (let b = 0; b + 1 < bounds.length; b++) writeBlock(w, p, bounds[b], bounds[b + 1], b + 2 === bounds.length);
  w.flush();
  const ad = adler32(data);
  w.put(ad >>> 24, 8); w.put((ad >>> 16) & 255, 8); w.put((ad >>> 8) & 255, 8); w.put(ad & 255, 8);
  return w.buf.slice(0, w.pos);
}
