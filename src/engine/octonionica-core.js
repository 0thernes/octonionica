// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA — Zero-Dependency Exact BigInt + Float64 Mathematical Core (All Six Pillars)

/**
 * Exact Fano-plane oriented triples defining Octonion multiplication O(Z):
 * (1,2,4), (2,3,5), (3,4,6), (4,5,7), (5,6,1), (6,7,2), (7,1,3).
 */
export const FANO_TRIPLES = Object.freeze([
  [1, 2, 4],
  [2, 3, 5],
  [3, 4, 6],
  [4, 5, 7],
  [5, 6, 1],
  [6, 7, 2],
  [7, 1, 3],
]);

// ============================================================================
// DETERMINISTIC SPLITMIX32 / XOSHIRO PRNG FOR REPRODUCIBLE STATS & TESTS
// ============================================================================

export function createRng(seed) {
  let a = (seed >>> 0) || 1;
  return {
    nextU32() {
      a = (a + 0x6d2b79f5) >>> 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return (t ^ (t >>> 14)) >>> 0;
    },
    nextFloat() {
      return this.nextU32() / 4294967296;
    },
    nextInt(lo, hi) {
      if (!Number.isInteger(lo) || !Number.isInteger(hi) || lo > hi) {
        throw new RangeError(`Invalid integer interval [${lo}, ${hi}]`);
      }
      return lo + (this.nextU32() % (hi - lo + 1));
    },
  };
}

// ============================================================================
// PILLAR I: FANO OCTONIONS O(Z) & CAYLEY-DICKSON SEDENIONS S(Z) (EXACT BIGINT)
// ============================================================================

export function octOf(arr) {
  if (!Array.isArray(arr) || arr.length !== 8) {
    throw new RangeError("Octonion requires exactly 8 components");
  }
  return arr.map((v) => BigInt(v));
}

export function octBasis(k) {
  if (!Number.isInteger(k) || k < 0 || k > 7) {
    throw new RangeError(`Octonion basis index out of range: ${k}`);
  }
  const r = [0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n];
  r[k] = 1n;
  return r;
}

export const octZero = () => [0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n];
export const octOne = () => [1n, 0n, 0n, 0n, 0n, 0n, 0n, 0n];
export const octAdd = (x, y) => x.map((v, i) => v + y[i]);
export const octSub = (x, y) => x.map((v, i) => v - y[i]);
export const octSmul = (c, x) => {
  const bc = BigInt(c);
  return x.map((v) => bc * v);
};
export const octConj = (x) => [x[0], -x[1], -x[2], -x[3], -x[4], -x[5], -x[6], -x[7]];
export const octNormSq = (x) => x.reduce((s, v) => s + v * v, 0n);
export const octEq = (x, y) => x.every((v, i) => v === y[i]);

export function octMul(x, y) {
  return [
    x[0] * y[0] - x[1] * y[1] - x[2] * y[2] - x[3] * y[3] - x[4] * y[4] - x[5] * y[5] - x[6] * y[6] - x[7] * y[7],
    x[0] * y[1] + x[1] * y[0] + x[2] * y[4] - x[4] * y[2] + x[5] * y[6] - x[6] * y[5] + x[3] * y[7] - x[7] * y[3],
    x[0] * y[2] + x[2] * y[0] + x[3] * y[5] - x[5] * y[3] + x[6] * y[7] - x[7] * y[6] + x[4] * y[1] - x[1] * y[4],
    x[0] * y[3] + x[3] * y[0] + x[4] * y[6] - x[6] * y[4] + x[7] * y[1] - x[1] * y[7] + x[5] * y[2] - x[2] * y[5],
    x[0] * y[4] + x[4] * y[0] + x[5] * y[7] - x[7] * y[5] + x[1] * y[2] - x[2] * y[1] + x[6] * y[3] - x[3] * y[6],
    x[0] * y[5] + x[5] * y[0] + x[6] * y[1] - x[1] * y[6] + x[2] * y[3] - x[3] * y[2] + x[7] * y[4] - x[4] * y[7],
    x[0] * y[6] + x[6] * y[0] + x[7] * y[2] - x[2] * y[7] + x[3] * y[4] - x[4] * y[3] + x[1] * y[5] - x[5] * y[1],
    x[0] * y[7] + x[7] * y[0] + x[1] * y[3] - x[3] * y[1] + x[4] * y[5] - x[5] * y[4] + x[2] * y[6] - x[6] * y[2],
  ];
}

export const octAssoc = (x, y, z) => octSub(octMul(octMul(x, y), z), octMul(x, octMul(y, z)));

export function sedMul(u, v) {
  return {
    lo: octSub(octMul(u.lo, v.lo), octMul(octConj(v.hi), u.hi)),
    hi: octAdd(octMul(v.hi, u.lo), octMul(u.hi, octConj(v.lo))),
  };
}

export const sedNormSq = (u) => octNormSq(u.lo) + octNormSq(u.hi);
export const sedIsZero = (u) => octEq(u.lo, octZero()) && octEq(u.hi, octZero());
export const SED_ZERO_DIV_U = Object.freeze({ lo: octBasis(1), hi: octBasis(2) });
export const SED_ZERO_DIV_V = Object.freeze({ lo: octBasis(3), hi: octBasis(6) });

/** Exact unimodular rank-4 Z-basis of ker(L_{e1+e10}) inside S(Z) (matches Spec.lean Sed.annBasis). */
export function sedAnnihilatorBasis() {
  return [
    { lo: octSmul(-1, octBasis(6)), hi: octBasis(3) },
    { lo: octBasis(7), hi: octBasis(5) },
    { lo: octBasis(3), hi: octBasis(6) },
    { lo: octSmul(-1, octBasis(5)), hi: octBasis(7) },
  ];
}

/** Float64 fast octonion/sedenion norm defect helper for statistical & interactive sweeps. */
export function octMulFloat(x, y) {
  return [
    x[0] * y[0] - x[1] * y[1] - x[2] * y[2] - x[3] * y[3] - x[4] * y[4] - x[5] * y[5] - x[6] * y[6] - x[7] * y[7],
    x[0] * y[1] + x[1] * y[0] + x[2] * y[4] - x[4] * y[2] + x[5] * y[6] - x[6] * y[5] + x[3] * y[7] - x[7] * y[3],
    x[0] * y[2] + x[2] * y[0] + x[3] * y[5] - x[5] * y[3] + x[6] * y[7] - x[7] * y[6] + x[4] * y[1] - x[1] * y[4],
    x[0] * y[3] + x[3] * y[0] + x[4] * y[6] - x[6] * y[4] + x[7] * y[1] - x[1] * y[7] + x[5] * y[2] - x[2] * y[5],
    x[0] * y[4] + x[4] * y[0] + x[5] * y[7] - x[7] * y[5] + x[1] * y[2] - x[2] * y[1] + x[6] * y[3] - x[3] * y[6],
    x[0] * y[5] + x[5] * y[0] + x[6] * y[1] - x[1] * y[6] + x[2] * y[3] - x[3] * y[2] + x[7] * y[4] - x[4] * y[7],
    x[0] * y[6] + x[6] * y[0] + x[7] * y[2] - x[2] * y[7] + x[3] * y[4] - x[4] * y[3] + x[1] * y[5] - x[5] * y[1],
    x[0] * y[7] + x[7] * y[0] + x[1] * y[3] - x[3] * y[1] + x[4] * y[5] - x[5] * y[4] + x[2] * y[6] - x[6] * y[2],
  ];
}

export function sedMulFloat(u, v) {
  const ulo = u.slice(0, 8), uhi = u.slice(8, 16);
  const vlo = v.slice(0, 8), vhi = v.slice(8, 16);
  const conj = (a) => [a[0], -a[1], -a[2], -a[3], -a[4], -a[5], -a[6], -a[7]];
  const lo1 = octMulFloat(ulo, vlo);
  const lo2 = octMulFloat(conj(vhi), uhi);
  const hi1 = octMulFloat(vhi, ulo);
  const hi2 = octMulFloat(uhi, conj(vlo));
  return [
    ...lo1.map((x, i) => x - lo2[i]),
    ...hi1.map((x, i) => x + hi2[i]),
  ];
}

// ============================================================================
// PILLAR II: 7D CROSS PRODUCT, G2 DERIVATIONS & S^6 NIJENHUIS TENSOR
// ============================================================================

export function v7Of(arr) {
  if (!Array.isArray(arr) || arr.length !== 7) {
    throw new RangeError("Vec7 requires exactly 7 components");
  }
  return arr.map((v) => BigInt(v));
}

export const v7Add = (u, v) => u.map((x, i) => x + v[i]);
export const v7Sub = (u, v) => u.map((x, i) => x - v[i]);
export const v7Smul = (c, u) => {
  const bc = BigInt(c);
  return u.map((x) => bc * x);
};
export const v7Dot = (u, v) => u.reduce((s, x, i) => s + x * v[i], 0n);
export const v7NormSq = (u) => v7Dot(u, u);
export const v7Eq = (u, v) => u.every((x, i) => x === v[i]);
export const v7ToOct = (u) => [0n, ...u];
export const v7OfOct = (o) => o.slice(1, 8);
export const v7Cross = (u, v) => v7OfOct(octMul(v7ToOct(u), v7ToOct(v)));
export const v7Phi3 = (u, v, w) => v7Dot(v7Cross(u, v), w);
export const v7Jacobi = (u, v, w) =>
  v7Add(v7Cross(u, v7Cross(v, w)), v7Add(v7Cross(v, v7Cross(w, u)), v7Cross(w, v7Cross(u, v))));

export function g2DerivA(x) {
  return [0n, x[6], x[3], -x[2], 0n, 0n, -x[1], 0n];
}

export function g2DerivB(x) {
  return [0n, -x[7], x[5], 0n, 0n, -x[2], 0n, x[1]];
}

export function s6NablaJ(p, A, B) {
  const c = v7Cross(A, B);
  return v7Sub(v7Smul(v7NormSq(p), c), v7Smul(v7Dot(c, p), p));
}

export function s6Nijenhuis(p, X, Y) {
  const jx = v7Cross(p, X);
  const jy = v7Cross(p, Y);
  return v7Add(
    v7Sub(s6NablaJ(p, jx, Y), s6NablaJ(p, jy, X)),
    v7Cross(p, v7Sub(s6NablaJ(p, Y, X), s6NablaJ(p, X, Y))),
  );
}

export function s6NijenhuisExpectedNormSq(p, X, Y) {
  const p2 = v7NormSq(p);
  const x2 = v7NormSq(X);
  const y2 = v7NormSq(Y);
  const xy = v7Dot(X, Y);
  const jxy = v7Dot(v7Cross(p, X), Y);
  return 16n * p2 * p2 * p2 * (x2 * y2 - xy * xy) - 16n * p2 * p2 * jxy * jxy;
}

// ============================================================================
// PILLAR III: 27D EXCEPTIONAL ALBERT JORDAN ALGEBRA J_3(O) & OP^2
// ============================================================================

export function albertZero() {
  return { a1: 0n, a2: 0n, a3: 0n, u1: octZero(), u2: octZero(), u3: octZero() };
}

export function albertId() {
  return { a1: 1n, a2: 1n, a3: 1n, u1: octZero(), u2: octZero(), u3: octZero() };
}

export function albertAdd(X, Y) {
  return {
    a1: X.a1 + Y.a1,
    a2: X.a2 + Y.a2,
    a3: X.a3 + Y.a3,
    u1: octAdd(X.u1, Y.u1),
    u2: octAdd(X.u2, Y.u2),
    u3: octAdd(X.u3, Y.u3),
  };
}

export function albertSmul(c, X) {
  const bc = BigInt(c);
  return {
    a1: bc * X.a1,
    a2: bc * X.a2,
    a3: bc * X.a3,
    u1: octSmul(bc, X.u1),
    u2: octSmul(bc, X.u2),
    u3: octSmul(bc, X.u3),
  };
}

export function albertEq(X, Y) {
  return (
    X.a1 === Y.a1 &&
    X.a2 === Y.a2 &&
    X.a3 === Y.a3 &&
    octEq(X.u1, Y.u1) &&
    octEq(X.u2, Y.u2) &&
    octEq(X.u3, Y.u3)
  );
}

export function albertMul2(X, Y) {
  const c1 = 2n * X.a1 * Y.a1 + 2n * octMul(X.u3, octConj(Y.u3))[0] + 2n * octMul(octConj(X.u2), Y.u2)[0];
  const c2 = 2n * X.a2 * Y.a2 + 2n * octMul(octConj(X.u3), Y.u3)[0] + 2n * octMul(X.u1, octConj(Y.u1))[0];
  const c3 = 2n * X.a3 * Y.a3 + 2n * octMul(X.u2, octConj(Y.u2))[0] + 2n * octMul(octConj(X.u1), Y.u1)[0];
  const w1 = octAdd(
    octAdd(octSmul(X.a2 + X.a3, Y.u1), octSmul(Y.a2 + Y.a3, X.u1)),
    octAdd(octMul(octConj(X.u3), octConj(Y.u2)), octMul(octConj(Y.u3), octConj(X.u2))),
  );
  const w2 = octAdd(
    octAdd(octSmul(X.a3 + X.a1, Y.u2), octSmul(Y.a3 + Y.a1, X.u2)),
    octAdd(octMul(octConj(X.u1), octConj(Y.u3)), octMul(octConj(Y.u1), octConj(X.u3))),
  );
  const w3 = octAdd(
    octAdd(octSmul(X.a1 + X.a2, Y.u3), octSmul(Y.a1 + Y.a2, X.u3)),
    octAdd(octMul(octConj(X.u2), octConj(Y.u1)), octMul(octConj(Y.u2), octConj(X.u1))),
  );
  return { a1: c1, a2: c2, a3: c3, u1: w1, u2: w2, u3: w3 };
}

export const albertTrace = (X) => X.a1 + X.a2 + X.a3;
export const albertQuadFormS = (X) =>
  X.a1 * X.a2 + X.a2 * X.a3 + X.a3 * X.a1 - octNormSq(X.u1) - octNormSq(X.u2) - octNormSq(X.u3);
export const albertDet = (X) =>
  X.a1 * X.a2 * X.a3 +
  2n * octMul(octMul(X.u1, X.u2), X.u3)[0] -
  X.a1 * octNormSq(X.u1) -
  X.a2 * octNormSq(X.u2) -
  X.a3 * octNormSq(X.u3);

export function albertAdjoint(X) {
  return {
    a1: X.a2 * X.a3 - octNormSq(X.u1),
    a2: X.a3 * X.a1 - octNormSq(X.u2),
    a3: X.a1 * X.a2 - octNormSq(X.u3),
    u1: octSub(octMul(octConj(X.u3), octConj(X.u2)), octSmul(X.a1, X.u1)),
    u2: octSub(octMul(octConj(X.u1), octConj(X.u3)), octSmul(X.a2, X.u2)),
    u3: octSub(octMul(octConj(X.u2), octConj(X.u1)), octSmul(X.a3, X.u3)),
  };
}

export function albertOp2Point(u, v) {
  return {
    a1: 1n,
    a2: octNormSq(u),
    a3: octNormSq(v),
    u1: octMul(octConj(u), v),
    u2: octConj(v),
    u3: u,
  };
}

export function albertEigenvalues(X) {
  const tr = Number(albertTrace(X));
  const s = Number(albertQuadFormS(X));
  const d = Number(albertDet(X));
  const p = s - (tr * tr) / 3;
  const q = (-2 * tr * tr * tr) / 27 + (tr * s) / 3 - d;
  const shift = tr / 3;
  if (p >= -1e-12) {
    const r = Math.cbrt(-q) + shift;
    return [r, r, r];
  }
  const m = 2 * Math.sqrt(-p / 3);
  const arg = Math.max(-1, Math.min(1, (3 * q) / (p * m)));
  const th = Math.acos(arg) / 3;
  return [
    m * Math.cos(th) + shift,
    m * Math.cos(th - (2 * Math.PI) / 3) + shift,
    m * Math.cos(th - (4 * Math.PI) / 3) + shift,
  ].sort((a, b) => a - b);
}

// ============================================================================
// PILLAR IV: E8 240 ROOTS, EXTENDED GOLAY [24,12,8], LEECH & RAMANUJAN TAU
// ============================================================================

export function enumerateTwoE8Roots() {
  const roots = [];
  for (let i = 0; i < 8; i++) {
    for (let j = i + 1; j < 8; j++) {
      for (const si of [-2, 2]) {
        for (const sj of [-2, 2]) {
          const v = [0, 0, 0, 0, 0, 0, 0, 0];
          v[i] = si;
          v[j] = sj;
          roots.push(v);
        }
      }
    }
  }
  for (let mask = 0; mask < 256; mask++) {
    let ones = 0;
    for (let i = 0; i < 8; i++) ones += (mask >> i) & 1;
    if (ones % 2 === 0) {
      const v = [];
      for (let i = 0; i < 8; i++) v.push((mask >> i) & 1 ? -1 : 1);
      roots.push(v);
    }
  }
  return roots;
}

/** Exact 8 simple roots of 2*E8 matching Spec.lean twoE8Basis (Gram matrix = 4 * G_{E8}). */
export const TWO_E8_BASIS = Object.freeze([
  [1, -1, -1, -1, -1, -1, -1, 1],
  [-2, 2, 0, 0, 0, 0, 0, 0],
  [0, -2, 2, 0, 0, 0, 0, 0],
  [0, 0, -2, 2, 0, 0, 0, 0],
  [0, 0, 0, -2, 2, 0, 0, 0],
  [0, 0, 0, 0, -2, 2, 0, 0],
  [0, 0, 0, 0, 0, -2, 2, 0],
  [2, 2, 0, 0, 0, 0, 0, 0],
]);

/** Compute the exact orthonormal Coxeter-Petrie eigenplane (bu, bv) + orthogonal 2nd eigenplane bw
 *  of the bipartite E8 Coxeter element w = prod_{i in A} s_i * prod_{j in B} s_j (order h = 30). */
export function computeE8CoxeterBasis() {
  const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  const refl = (alpha) => {
    const n2 = dot(alpha, alpha);
    return Array.from({ length: 8 }, (_, i) =>
      Array.from({ length: 8 }, (_, j) => (i === j ? 1 : 0) - (2 * alpha[i] * alpha[j]) / n2),
    );
  };
  const mm = (M, N) =>
    Array.from({ length: 8 }, (_, i) =>
      Array.from({ length: 8 }, (_, j) => {
        let s = 0;
        for (let k = 0; k < 8; k++) s += M[i][k] * N[k][j];
        return s;
      }),
    );
  const mv = (M, v) => M.map((row) => dot(row, v));
  let W = Array.from({ length: 8 }, (_, i) => Array.from({ length: 8 }, (_, j) => (i === j ? 1 : 0)));
  for (const idx of [0, 2, 4, 6, 1, 3, 5, 7]) {
    W = mm(W, refl(TWO_E8_BASIS[idx]));
  }
  const seed = [1.0, 0.2, -0.3, 0.5, 0.1, -0.4, 0.7, -0.2];
  const projectEigen = (mFreq) => {
    let wk = [...seed];
    const re = new Array(8).fill(0);
    const im = new Array(8).fill(0);
    for (let k = 0; k < 30; k++) {
      const th = (-2 * Math.PI * mFreq * k) / 30;
      const c = Math.cos(th), s = Math.sin(th);
      for (let i = 0; i < 8; i++) {
        re[i] += c * wk[i];
        im[i] += s * wk[i];
      }
      wk = mv(W, wk);
    }
    return [re, im];
  };
  const norm = (a) => {
    const l = Math.hypot(...a);
    return a.map((x) => x / l);
  };
  const [u, v] = projectEigen(1);
  const bu = norm(u);
  const bv = norm(v.map((x, i) => x - dot(v, bu) * bu[i]));
  const [w] = projectEigen(7);
  const bw = norm(w.map((x, i) => x - dot(w, bu) * bu[i] - dot(w, bv) * bv[i]));
  return { bu, bv, bw, W };
}

const _E8_COXETER_BASIS = computeE8CoxeterBasis();

/** True 3D Coxeter-Petrie projection of all 240 roots of E8 (exact 8 concentric rings of 30!). */
export function e8PetrieProjection3D(phase = 0) {
  const roots = enumerateTwoE8Roots();
  const { bu, bv, bw } = _E8_COXETER_BASIS;
  const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  const invSqrt8 = 1 / Math.sqrt(8);
  const cp = Math.cos(phase), sp = Math.sin(phase);
  return roots.map((r, idx) => {
    const x0 = dot(r, bu) * invSqrt8;
    const y0 = dot(r, bv) * invSqrt8;
    const z0 = dot(r, bw) * invSqrt8;
    return {
      x: x0 * cp - y0 * sp,
      y: x0 * sp + y0 * cp,
      z: z0,
      isSpinor: idx >= 112,
      raw: r,
    };
  });
}

export function golayRows() {
  const nqr0 = new Set([0, 2, 6, 7, 8, 10]);
  const rows = [];
  let r0 = 1;
  for (let j = 0; j < 11; j++) r0 |= 1 << (13 + j);
  rows.push(r0 >>> 0);
  for (let i = 0; i < 11; i++) {
    let r = (1 << (i + 1)) | (1 << 12);
    for (let j = 0; j < 11; j++) {
      const d = (j + 11 - i) % 11;
      if (nqr0.has(d)) r |= 1 << (13 + j);
    }
    rows.push(r >>> 0);
  }
  return rows;
}

export function popcount24(x) {
  let c = 0;
  let v = x >>> 0;
  while (v) {
    c += v & 1;
    v >>>= 1;
  }
  return c;
}

export function golayWeightHistogram() {
  const rows = golayRows();
  const hist = new Map();
  for (let msg = 0; msg < 4096; msg++) {
    let code = 0;
    for (let i = 0; i < 12; i++) {
      if ((msg >> i) & 1) code ^= rows[i];
    }
    const w = popcount24(code);
    hist.set(w, (hist.get(w) || 0) + 1);
  }
  return Object.fromEntries([...hist.entries()].sort((a, b) => a[0] - b[0]));
}

export function ramanujanTauTable(nMax) {
  if (!Number.isInteger(nMax) || nMax < 1) {
    throw new RangeError("nMax must be a positive integer");
  }
  const euler = new Array(nMax).fill(0n);
  euler[0] = 1n;
  for (let m = 1; ; m++) {
    const p1 = (m * (3 * m - 1)) / 2;
    const p2 = (m * (3 * m + 1)) / 2;
    if (p1 >= nMax && p2 >= nMax) break;
    const sgn = m % 2 === 1 ? -1n : 1n;
    if (p1 < nMax) euler[p1] += sgn;
    if (p2 < nMax) euler[p2] += sgn;
  }
  const mul = (a, b) => {
    const c = new Array(nMax).fill(0n);
    for (let i = 0; i < nMax; i++) {
      if (a[i] === 0n) continue;
      for (let j = 0; j < nMax - i; j++) c[i + j] += a[i] * b[j];
    }
    return c;
  };
  const e2 = mul(euler, euler);
  const e4 = mul(e2, e2);
  const e8 = mul(e4, e4);
  const e16 = mul(e8, e8);
  const e24 = mul(e16, e8);
  const tau = [0n];
  for (let n = 1; n <= nMax; n++) tau.push(e24[n - 1]);
  return tau;
}

export function sigmaPowBig(k, n) {
  if (!Number.isInteger(k) || k < 0) throw new RangeError(`k must be a non-negative integer: ${k}`);
  if (!Number.isInteger(n) || n < 1) throw new RangeError(`n must be a positive integer: ${n}`);
  const bk = BigInt(k);
  let sum = 0n;
  for (let d = 1; d <= n; d++) {
    if (n % d === 0) sum += BigInt(d) ** bk;
  }
  return sum;
}

/** Exact Conway 24D scaled Leech lattice sqrt(8)*Lambda_24 membership predicate matching Spec.lean. */
export function isInLeech24(x) {
  if (!Array.isArray(x) || x.length !== 24) throw new RangeError("Leech vector requires 24 integer coordinates");
  const rows = golayRows();
  const vals = x.map((v) => BigInt(v));
  const mod2 = (v) => ((v % 2n) + 2n) % 2n;
  const mod8 = (v) => ((v % 8n) + 8n) % 8n;
  const m = mod2(vals[0]);
  if (!vals.every((v) => mod2(v) === m)) return false;
  const sum = vals.reduce((s, v) => s + v, 0n);
  if (mod8(sum) !== 4n * m) return false;
  let bits = 0;
  for (let i = 0; i < 24; i++) {
    const q = (vals[i] - m) / 2n;
    if (mod2(q) === 1n) bits |= 1 << i;
  }
  bits >>>= 0;
  return rows.every((r) => popcount24(bits & r) % 2 === 0);
}

// ============================================================================
// PILLAR V: FIBONACCI ANYONS OVER Z[phi] ⊂ Z[zeta_10] & UNITARY SU(2) BRAIDING
// ============================================================================

export const goldenAdd = (x, y) => [x[0] + y[0], x[1] + y[1]];
export const goldenSub = (x, y) => [x[0] - y[0], x[1] - y[1]];
export const goldenMul = (x, y) => [x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1]];
export const goldenGaloisConj = (x) => [x[0] + x[1], -x[1]];

export const cycAdd = (x, y) => x.map((v, i) => v + y[i]);
export const cycSub = (x, y) => x.map((v, i) => v - y[i]);
export const cycNeg = (x) => x.map((v) => -v);
export const cycEq = (x, y) => x.every((v, i) => v === y[i]);
export const cycOfGolden = (g) => [g[0] + g[1], 0n, g[1], -g[1]];

export function cycMul(x, y) {
  const r0 = x[0] * y[0];
  const r1 = x[0] * y[1] + x[1] * y[0];
  const r2 = x[0] * y[2] + x[1] * y[1] + x[2] * y[0];
  const r3 = x[0] * y[3] + x[1] * y[2] + x[2] * y[1] + x[3] * y[0];
  const r4 = x[1] * y[3] + x[2] * y[2] + x[3] * y[1];
  const r5 = x[2] * y[3] + x[3] * y[2];
  const r6 = x[3] * y[3];
  const s5 = r5 + r6, s4 = r4 - r6, s3 = r3 + r6, s2 = r2 - r6;
  const t4 = s4 + s5, t3 = s3 - s5, t2 = s2 + s5, t1 = r1 - s5;
  return [r0 - t4, t1 + t4, t2 - t4, t3 + t4];
}

export function cycPow(x, n) {
  if (!Number.isInteger(n) || n < 0) throw new RangeError(`cycPow exponent must be a non-negative integer: ${n}`);
  let acc = [1n, 0n, 0n, 0n];
  for (let i = 0; i < n; i++) acc = cycMul(acc, x);
  return acc;
}

/** Exact complex conjugation involution z |-> z^-1 = 1 - z + z^2 - z^3 on Z[zeta_10]. */
export const cycConj = (x) => [x[0] + x[1], -x[1], x[1] - x[3], -x[1] - x[2]];

export const mat2Dag = (A) => [cycConj(A[0]), cycConj(A[2]), cycConj(A[1]), cycConj(A[3])];

export const FIB_METRIC_H = Object.freeze([
  [1n, 0n, 0n, 0n],
  [0n, 0n, 0n, 0n],
  [0n, 0n, 0n, 0n],
  cycOfGolden([-1n, 1n]),
]);

export const mat2Mul = (A, B) => [
  cycAdd(cycMul(A[0], B[0]), cycMul(A[1], B[2])),
  cycAdd(cycMul(A[0], B[1]), cycMul(A[1], B[3])),
  cycAdd(cycMul(A[2], B[0]), cycMul(A[3], B[2])),
  cycAdd(cycMul(A[2], B[1]), cycMul(A[3], B[3])),
];
export const mat2Eq = (A, B) => A.every((m, i) => cycEq(m, B[i]));
export const mat2Scale = (s, A) => A.map((m) => cycMul(s, m));
export const mat2Tr = (A) => cycAdd(A[0], A[3]);
export const mat2Det = (A) => cycSub(cycMul(A[0], A[3]), cycMul(A[1], A[2]));
export const MAT2_ID = Object.freeze([
  [1n, 0n, 0n, 0n],
  [0n, 0n, 0n, 0n],
  [0n, 0n, 0n, 0n],
  [1n, 0n, 0n, 0n],
]);

export function fibonacciAnyonMatrices() {
  const z = [0n, 1n, 0n, 0n];
  const pi = cycOfGolden([-1n, 1n]);
  const F = [pi, pi, [1n, 0n, 0n, 0n], cycNeg(pi)];
  const R = [cycPow(z, 6), [0n, 0n, 0n, 0n], [0n, 0n, 0n, 0n], cycPow(z, 3)];
  const RInv = [cycPow(z, 4), [0n, 0n, 0n, 0n], [0n, 0n, 0n, 0n], cycPow(z, 7)];
  const sigma1 = R;
  const sigma2 = mat2Mul(mat2Mul(F, R), F);
  const sigma2Inv = mat2Mul(mat2Mul(F, RInv), F);
  const W = mat2Mul(sigma1, sigma2Inv);
  return { F, R, RInv, sigma1, sigma2, sigma2Inv, W, z };
}

/** Complex unitary SU(2) Bloch-sphere orbit of Fibonacci vs Ising/Clifford braiding. */
export function fibonacciBlochOrbit(wordBits) {
  const phi = (1 + Math.sqrt(5)) / 2;
  const pi = 1 / phi;
  const sp = Math.sqrt(pi);
  // Complex helper [re, im]
  const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  const cadd = (a, b) => [a[0] + b[0], a[1] + b[1]];
  const expi = (th) => [Math.cos(th), Math.sin(th)];
  const F = [
    [[pi, 0], [sp, 0]],
    [[sp, 0], [-pi, 0]],
  ];
  const R = [
    [expi((-4 * Math.PI) / 5), [0, 0]],
    [[0, 0], expi((3 * Math.PI) / 5)],
  ];
  const Rinv = [
    [expi((4 * Math.PI) / 5), [0, 0]],
    [[0, 0], expi((-3 * Math.PI) / 5)],
  ];
  const mm = (A, B) => [
    [cadd(cmul(A[0][0], B[0][0]), cmul(A[0][1], B[1][0])), cadd(cmul(A[0][0], B[0][1]), cmul(A[0][1], B[1][1]))],
    [cadd(cmul(A[1][0], B[0][0]), cmul(A[1][1], B[1][0])), cadd(cmul(A[1][0], B[0][1]), cmul(A[1][1], B[1][1]))],
  ];
  const s1 = R;
  const s2 = mm(mm(F, R), F);
  const s1i = Rinv;
  const s2i = mm(mm(F, Rinv), F);
  const gens = [s1, s2, s1i, s2i];

  let psi = [[1, 0], [0, 0]];
  const points = [];
  for (const gIdx of wordBits) {
    const M = gens[gIdx & 3];
    psi = [
      cadd(cmul(M[0][0], psi[0]), cmul(M[0][1], psi[1])),
      cadd(cmul(M[1][0], psi[0]), cmul(M[1][1], psi[1])),
    ];
    // Bloch coordinates: x = 2 Re(a* b), y = 2 Im(a* b), z = |a|^2 - |b|^2
    const a = psi[0], b = psi[1];
    const abRe = a[0] * b[0] + a[1] * b[1];
    const abIm = a[0] * b[1] - a[1] * b[0];
    const x = 2 * abRe;
    const y = 2 * abIm;
    const z = a[0] * a[0] + a[1] * a[1] - (b[0] * b[0] + b[1] * b[1]);
    points.push([x, y, z]);
  }
  return points;
}

// ============================================================================
// PILLAR VI: MARKOV CUBIC TREE, FIBONACCI/PELL BRANCHES & UNIQUENESS AUDIT
// ============================================================================

export const isMarkovTriple = (x, y, z) => {
  const bx = BigInt(x), by = BigInt(y), bz = BigInt(z);
  return bx * bx + by * by + bz * bz === 3n * bx * by * bz;
};

export function fibBig(n) {
  if (!Number.isInteger(n) || n < 0) throw new RangeError(`fibBig index must be a non-negative integer: ${n}`);
  let a = 0n, b = 1n;
  for (let i = 0; i < n; i++) [a, b] = [b, a + b];
  return a;
}

export function pellBig(n) {
  if (!Number.isInteger(n) || n < 0) throw new RangeError(`pellBig index must be a non-negative integer: ${n}`);
  let a = 0n, b = 1n;
  for (let i = 0; i < n; i++) [a, b] = [b, 2n * b + a];
  return a;
}

export function generateMarkovTree(maxZ = 50000n) {
  const limit = BigInt(maxZ);
  if (limit < 1n) throw new RangeError("maxZ must be >= 1");
  const seen = new Set();
  const byMax = new Map();
  const triples = [];
  const queue = [[1n, 1n, 1n]];
  seen.add("1,1,1");

  while (queue.length > 0) {
    const [x, y, z] = queue.shift();
    triples.push([x, y, z]);
    if (!byMax.has(z)) byMax.set(z, []);
    byMax.get(z).push([x, y, z]);
    const candidates = [
      [x, z, 3n * x * z - y],
      [y, z, 3n * y * z - x],
      [x, y, 3n * x * y - z],
    ];
    for (const cand of candidates) {
      const s = [...cand].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
      if (s[2] > z && s[2] <= limit) {
        const key = `${s[0]},${s[1]},${s[2]}`;
        if (!seen.has(key)) {
          seen.add(key);
          queue.push(s);
        }
      }
    }
  }
  const uniqueAll = [...byMax.values()].every((list) => list.length === 1);
  return { triples, distinctMaxCount: byMax.size, uniqueAll };
}
