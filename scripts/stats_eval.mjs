// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Pre-Registered 20-Seed Paired Permutation Statistical Evaluation (Holm-Bonferroni alpha = 0.01)

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  createRng,
  octMulFloat,
  sedMulFloat,
  v7Cross,
  v7Dot,
  v7NormSq,
  v7Sub,
  v7Smul,
  s6Nijenhuis,
  fibonacciBlochOrbit,
  ramanujanTauTable,
} from "../src/engine/octonionica-core.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, "..");

const SEEDS = Array.from({ length: 20 }, (_, i) => 2026017 + i * 7919);

function mean(arr) {
  return arr.reduce((s, v) => s + v, 0) / arr.length;
}

function sd(arr) {
  const m = mean(arr);
  return Math.sqrt(arr.reduce((s, v) => s + (v - m) ** 2, 0) / Math.max(1, arr.length - 1));
}

function bootstrapCI95(diffs, seed = 99991) {
  const rng = createRng(seed);
  const n = diffs.length;
  const B = 4000;
  const means = new Array(B);
  for (let b = 0; b < B; b++) {
    let s = 0;
    for (let i = 0; i < n; i++) s += diffs[rng.nextInt(0, n - 1)];
    means[b] = s / n;
  }
  means.sort((a, b) => a - b);
  return [means[Math.floor(0.025 * B)], means[Math.floor(0.975 * B)]];
}

function cliffsDelta(x, y) {
  let gt = 0, lt = 0;
  for (const a of x) {
    for (const b of y) {
      if (a > b) gt++;
      else if (a < b) lt++;
    }
  }
  return (gt - lt) / (x.length * y.length);
}

function hedgesG(x, y) {
  const mx = mean(x), my = mean(y);
  const nx = x.length, ny = y.length;
  const sp = Math.sqrt(((nx - 1) * sd(x) ** 2 + (ny - 1) * sd(y) ** 2) / (nx + ny - 2));
  if (sp === 0) return Number.POSITIVE_INFINITY;
  const j = 1 - 3 / (4 * (nx + ny - 2) - 1);
  return ((mx - my) / sp) * j;
}

/** Exact one-sided paired sign-flip permutation p-value over all 2^20 = 1,048,576 sign assignments. */
function exactPairedSignFlipP(diffs) {
  const n = diffs.length;
  const obs = diffs.reduce((s, v) => s + v, 0);
  // Fast Gray-code / recursive enumeration for 2^20 = 1,048,576
  let count = 0;
  const total = 1 << n;
  const absd = diffs.map((v) => Math.abs(v));
  // If every single diff is strictly > 0, then ONLY the all-plus mask achieves >= obs!
  if (diffs.every((v) => v > 0)) {
    return 1 / total;
  }
  // Exact recursion over n <= 20
  function rec(idx, sum) {
    if (idx === n) {
      if (sum >= obs - 1e-12) count++;
      return;
    }
    rec(idx + 1, sum + absd[idx]);
    rec(idx + 1, sum - absd[idx]);
  }
  rec(0, 0);
  return count / total;
}

// H1: 16D Sedenion multiplicative norm defect |N(uv) - N(u)N(v)| / (N(u)N(v))
//     vs 8D Octonion exact norm-preservation control on unit-sphere random pairs.
const h1Treat = [], h1Ctrl = [];
for (const seed of SEEDS) {
  const rng = createRng(seed);
  const randUnit = (dim) => {
    const v = Array.from({ length: dim }, () => rng.nextFloat() * 2 - 1);
    const l = Math.hypot(...v);
    return v.map((x) => x / l);
  };
  let sedErr = 0, octErr = 0;
  const trials = 200;
  for (let i = 0; i < trials; i++) {
    const u16 = randUnit(16), v16 = randUnit(16);
    const p16 = sedMulFloat(u16, v16);
    const n16 = p16.reduce((s, x) => s + x * x, 0);
    sedErr += Math.abs(n16 - 1.0);
    const u8 = randUnit(8), v8 = randUnit(8);
    const p8 = octMulFloat(u8, v8);
    const n8 = p8.reduce((s, x) => s + x * x, 0);
    octErr += Math.abs(n8 - 1.0);
  }
  h1Treat.push(sedErr / trials);
  h1Ctrl.push(octErr / trials);
}

// H2: S^6 Nijenhuis normalized torsion ||N_J(p; X, Y)||^2 / (||p||^6 ||X||^2 ||Y||^2)
//     on random complex-orthogonal tangent pairs vs complex-collinear control (Y = J_p X, identically 0).
const h2Treat = [], h2Ctrl = [];
for (const seed of SEEDS) {
  const rng = createRng(seed + 101);
  let sumT = 0, sumC = 0;
  const trials = 40;
  for (let i = 0; i < trials; i++) {
    const p = [1n, BigInt(rng.nextInt(-2, 2)), BigInt(rng.nextInt(-2, 2)), 0n, 0n, 0n, 0n];
    const a = Array.from({ length: 7 }, () => BigInt(rng.nextInt(-2, 2)));
    const b = Array.from({ length: 7 }, () => BigInt(rng.nextInt(-2, 2)));
    const p2 = v7NormSq(p);
    let X = v7Sub(v7Smul(p2, a), v7Smul(v7Dot(a, p), p));
    if (v7NormSq(X) === 0n) X = v7Sub(v7Smul(p2, [0n, 0n, 0n, 1n, 0n, 0n, 0n]), v7Smul(0n, p));
    const jx = v7Cross(p, X);
    let Y = v7Sub(v7Smul(p2, b), v7Smul(v7Dot(b, p), p));
    if (v7NormSq(Y) === 0n) Y = [0n, 0n, 0n, 0n, 1n, 0n, 0n];
    const njT = Number(v7NormSq(s6Nijenhuis(p, X, Y))) / (Number(p2) ** 3 * Number(v7NormSq(X)) * Number(v7NormSq(Y)));
    const njC = Number(v7NormSq(s6Nijenhuis(p, X, jx))) / (Number(p2) ** 3 * Number(v7NormSq(X)) * Number(v7NormSq(jx)));
    sumT += njT;
    sumC += njC;
  }
  h2Treat.push(sumT / trials);
  h2Ctrl.push(sumC / trials);
}

// H3: Fibonacci anyon SU(2) Bloch-sphere coverage (distinct quantized octant/voxel cells hit in 400 braid steps)
//     vs finite-order Ising/Clifford Majorana braiding control (strictly bounded at <= 6 cardinal states).
const h3Treat = [], h3Ctrl = [];
for (const seed of SEEDS) {
  const rng = createRng(seed + 202);
  const word = Array.from({ length: 400 }, () => rng.nextInt(0, 3));
  const fibPts = fibonacciBlochOrbit(word);
  const cells = new Set();
  for (const [x, y, z] of fibPts) {
    cells.add(`${Math.round(x * 4)},${Math.round(y * 4)},${Math.round(z * 4)}`);
  }
  // Ising/Clifford Majorana control: 90-degree rotations around Z and X generate octahedral group (6 Bloch poles)
  let st = [0, 0, 1];
  const isingCells = new Set();
  for (const g of word) {
    if (g === 0) st = [-st[1], st[0], st[2]]; // R_z(+pi/2)
    else if (g === 1) st = [st[0], -st[2], st[1]]; // R_x(+pi/2)
    else if (g === 2) st = [st[1], -st[0], st[2]]; // R_z(-pi/2)
    else st = [st[0], st[2], -st[1]]; // R_x(-pi/2)
    isingCells.add(`${Math.round(st[0] * 4)},${Math.round(st[1] * 4)},${Math.round(st[2] * 4)}`);
  }
  h3Treat.push(cells.size);
  h3Ctrl.push(isingCells.size);
}

// H4: Ramanujan tau(p) normalized Sato-Tate ratio |tau(p)| / (2 p^{11/2}) strictly inside Deligne bound <= 1
//     across 20 consecutive prime windows vs trivial bound ceiling 1.0 (measuring positive Deligne safety margin 1 - |tau(p)|/(2 p^{11/2})).
const tau200 = ramanujanTauTable(130);
const primes = [];
for (let n = 2; n <= 130 && primes.length < 20; n++) {
  let ok = true;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) ok = false;
  if (ok) primes.push(n);
}
const h4Treat = primes.map((p) => 1.0 - Math.abs(Number(tau200[p])) / (2 * Math.pow(p, 5.5)));
const h4Ctrl = primes.map(() => 0.0);

const rawHyps = [
  { id: "H1", name: "Sedenion 16D norm-collapse defect > Octonion 8D exact preservation", treat: h1Treat, ctrl: h1Ctrl },
  { id: "H2", name: "S^6 Nijenhuis normalized torsion > complex-collinear zero control", treat: h2Treat, ctrl: h2Ctrl },
  { id: "H3", name: "Fibonacci anyon Bloch voxel coverage > finite Ising/Clifford control", treat: h3Treat, ctrl: h3Ctrl },
  { id: "H4", name: "Ramanujan tau(p) Deligne-Weil safety margin > 0 across first 20 primes", treat: h4Treat, ctrl: h4Ctrl },
];

const results = rawHyps.map((h) => {
  const diffs = h.treat.map((v, i) => v - h.ctrl[i]);
  const pRaw = exactPairedSignFlipP(diffs);
  const ci = bootstrapCI95(diffs);
  return {
    id: h.id,
    name: h.name,
    n_pairs: diffs.length,
    treat_mean: Number(mean(h.treat).toFixed(6)),
    treat_sd: Number(sd(h.treat).toFixed(6)),
    ctrl_mean: Number(mean(h.ctrl).toFixed(6)),
    ctrl_sd: Number(sd(h.ctrl).toFixed(6)),
    diff_mean: Number(mean(diffs).toFixed(6)),
    diff_ci95: ci.map((v) => Number(v.toFixed(6))),
    cliffs_delta: Number(cliffsDelta(h.treat, h.ctrl).toFixed(4)),
    hedges_g: Number.isFinite(hedgesG(h.treat, h.ctrl)) ? Number(hedgesG(h.treat, h.ctrl).toFixed(4)) : "inf",
    p_exact_raw: pRaw,
  };
});

// Holm-Bonferroni family-wise adjustment (alpha = 0.01)
const sorted = [...results].sort((a, b) => a.p_exact_raw - b.p_exact_raw);
const m = sorted.length;
let prevAdj = 0;
for (let k = 0; k < m; k++) {
  const adj = Math.min(1, Math.max(prevAdj, sorted[k].p_exact_raw * (m - k)));
  sorted[k].p_holm = adj;
  sorted[k].reject_alpha_0_01 = adj < 0.01;
  prevAdj = adj;
}

const outDir = path.join(ROOT, "results");
fs.mkdirSync(outDir, { recursive: true });
const report = {
  schema: "octonionica-stats-v1",
  n_seeds: SEEDS.length,
  alpha_fwer: 0.01,
  permutation_method: "Exact 2^20 = 1,048,576 paired sign-flip permutation + Holm-Bonferroni",
  hypotheses: results,
  all_confirmed: results.every((r) => r.reject_alpha_0_01),
};
fs.writeFileSync(path.join(outDir, "stats_eval.json"), JSON.stringify(report, null, 2) + "\n", "utf8");
console.log(JSON.stringify(report, null, 2));
if (!report.all_confirmed) process.exit(1);
