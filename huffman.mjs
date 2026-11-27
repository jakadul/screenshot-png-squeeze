// Huffman code lengths and the DEFLATE dynamic block header: length-limited codes by package-merge, canonical codes,
// and the code-length header written in the cheapest of its run-length encodings.

/**
 * Optimal code lengths of at most `maxBits` for `freqs` (package-merge). Every used symbol gets a length; when fewer
 * than two symbols are used, the code is padded to two symbols of length 1 so every decoder takes it as complete.
 */
export function codeLengths(freqs, maxBits, out = new Uint8Array(freqs.length)) {
  out.fill(0);
  const syms = [];
  for (let i = 0; i < freqs.length; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length < 2) {
    const a = syms.length === 1 ? syms[0] : 0;
    out[a] = 1;
    out[a === 0 ? 1 : 0] = 1;
    return out;
  }
  syms.sort((x, y) => freqs[x] - freqs[y] || x - y);
  const n = syms.length;
  if (huffmanDepths(freqs, syms, out) <= maxBits) return out;
  out.fill(0);
  // Too deep: package-merge. Items: weight, and either a leaf index (into syms) or two children, in flat arrays.
  const cap = 2 * n * maxBits + 4;
  const w = new Float64Array(cap);
  const leaf = new Int32Array(cap);
  const left = new Int32Array(cap);
  const right = new Int32Array(cap);
  let top = 0;
  const leaves = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    w[top] = freqs[syms[i]];
    leaf[top] = i;
    leaves[i] = top++;
  }
  let list = Array.from(leaves);
  for (let level = 1; level < maxBits; level++) {
    // Package the current list in pairs and merge with the leaves.
    const packs = [];
    for (let i = 0; i + 1 < list.length; i += 2) {
      w[top] = w[list[i]] + w[list[i + 1]];
      leaf[top] = -1;
      left[top] = list[i];
      right[top] = list[i + 1];
      packs.push(top++);
    }
    const merged = [];
    let a = 0;
    let b = 0;
    while (a < n || b < packs.length) {
      if (b >= packs.length || (a < n && w[leaves[a]] <= w[packs[b]])) merged.push(leaves[a++]);
      else merged.push(packs[b++]);
    }
    list = merged;
  }
  const stack = [];
  for (let i = 0; i < 2 * n - 2; i++) stack.push(list[i]);
  while (stack.length > 0) {
    const it = stack.pop();
    if (leaf[it] >= 0) out[syms[leaf[it]]]++;
    else {
      stack.push(left[it]);
      stack.push(right[it]);
    }
  }
  return out;
}

const hw = new Float64Array(2 * 320);
const hparent = new Int32Array(2 * 320);

/**
 * Plain Huffman depths of `syms` (sorted by frequency, at least two) into `out`, by the two-queue method; returns the
 * deepest.
 */
function huffmanDepths(freqs, syms, out) {
  const n = syms.length;
  for (let i = 0; i < n; i++) hw[i] = freqs[syms[i]];
  // Leaves 0..n-1, internal nodes n..2n-2 in the order they are made (their weights ascend).
  let a = 0;
  let b = n;
  let next = n;
  while (next < 2 * n - 1) {
    let x;
    let y;
    if (a < n && (b >= next || hw[a] <= hw[b])) x = a++;
    else x = b++;
    if (a < n && (b >= next || hw[a] <= hw[b])) y = a++;
    else y = b++;
    hw[next] = hw[x] + hw[y];
    hparent[x] = next;
    hparent[y] = next;
    next++;
  }
  // Depths from the root down: internal nodes are made after their children.
  const root = 2 * n - 2;
  hw[root] = 0;
  let deepest = 0;
  for (let k = root - 1; k >= 0; k--) {
    hw[k] = hw[hparent[k]] + 1;
    if (k < n) {
      out[syms[k]] = hw[k];
      if (hw[k] > deepest) deepest = hw[k];
    }
  }
  return deepest;
}

/** Canonical codes (bit-reversed, ready for LSB-first writing) for code lengths. */
export function canonicalCodes(lengths, out = new Uint16Array(lengths.length)) {
  const count = new Uint16Array(16);
  for (let i = 0; i < lengths.length; i++) count[lengths[i]]++;
  count[0] = 0;
  const next = new Uint16Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) {
    code = (code + count[b - 1]) << 1;
    next[b] = code;
  }
  for (let i = 0; i < lengths.length; i++) {
    const len = lengths[i];
    if (len === 0) continue;
    let c = next[len]++;
    let r = 0;
    for (let k = 0; k < len; k++) {
      r = (r << 1) | (c & 1);
      c >>>= 1;
    }
    out[i] = r;
  }
  return out;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** The run-length tokens of a code-length sequence: [symbol, extra] pairs; `use` bit 1 = 16, 2 = 17, 4 = 18. */
function rleTokens(lens, use) {
  const toks = [];
  const n = lens.length;
  let i = 0;
  while (i < n) {
    const v = lens[i];
    let run = 1;
    while (i + run < n && lens[i + run] === v) run++;
    i += run;
    if (v === 0) {
      while (run >= 11 && use & 4) {
        const r = Math.min(run, 138);
        toks.push(18, r - 11);
        run -= r;
      }
      while (run >= 3 && use & 2) {
        const r = Math.min(run, 10);
        toks.push(17, r - 3);
        run -= r;
      }
    } else if (run >= 4 && use & 1) {
      toks.push(v, 0);
      run--;
      while (run >= 3) {
        const r = Math.min(run, 6);
        toks.push(16, r - 3);
        run -= r;
      }
    }
    while (run-- > 0) toks.push(v, 0);
  }
  return toks;
}

const CL_EXTRA = { 16: 2, 17: 3, 18: 7 };

/**
 * The cheapest header for a dynamic block of litlen and dist code lengths: {bits, hlit, hdist, hclen, clLens, toks}.
 */
export function planHeader(llLens, dLens) {
  let hlit = 286;
  while (hlit > 257 && llLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && dLens[hdist - 1] === 0) hdist--;
  const all = new Uint8Array(hlit + hdist);
  all.set(llLens.subarray(0, hlit), 0);
  all.set(dLens.subarray(0, hdist), hlit);
  let best = null;
  const freqs = new Uint32Array(19);
  const clLens = new Uint8Array(19);
  for (let use = 0; use < 8; use++) {
    const toks = rleTokens(all, use);
    freqs.fill(0);
    for (let t = 0; t < toks.length; t += 2) freqs[toks[t]]++;
    codeLengths(freqs, 7, clLens);
    let hclen = 19;
    while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
    let bits = 14 + 3 * hclen;
    for (let t = 0; t < toks.length; t += 2) bits += clLens[toks[t]] + (CL_EXTRA[toks[t]] ?? 0);
    if (best === null || bits < best.bits) best = { bits, hlit, hdist, hclen, clLens: clLens.slice(), toks };
  }
  return best;
}

/** An LSB-first bit writer into a growing byte buffer. */
export class BitWriter {
  constructor(cap = 1 << 16) {
    this.buf = new Uint8Array(cap);
    this.pos = 0;
    this.acc = 0;
    this.nbits = 0;
  }

  bits(value, n) {
    this.acc |= value << this.nbits;
    this.nbits += n;
    while (this.nbits >= 8) {
      if (this.pos === this.buf.length) {
        const b = new Uint8Array(this.buf.length * 2);
        b.set(this.buf);
        this.buf = b;
      }
      this.buf[this.pos++] = this.acc & 255;
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }

  header(h) {
    this.bits(h.hlit - 257, 5);
    this.bits(h.hdist - 1, 5);
    this.bits(h.hclen - 4, 4);
    for (let i = 0; i < h.hclen; i++) this.bits(h.clLens[CL_ORDER[i]], 3);
    const codes = canonicalCodes(h.clLens);
    for (let t = 0; t < h.toks.length; t += 2) {
      const s = h.toks[t];
      this.bits(codes[s], h.clLens[s]);
      if (s >= 16) this.bits(h.toks[t + 1], CL_EXTRA[s]);
    }
  }

  finish() {
    if (this.nbits > 0) this.bits(0, 8 - this.nbits);
    return this.buf.subarray(0, this.pos);
  }
}
