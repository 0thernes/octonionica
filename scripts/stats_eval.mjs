// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Pre-Registered 20-Seed Paired Permutation Statistical Evaluation (Holm-Bonferroni alpha = 0.01)
// Includes true Box-Muller Gaussian Haar-uniform sphere sampling, exact analytical benchmark checks,
// two-arm stochastic covering-radius convergence, and an explicit true-null negative control (H0_null).

import crypto from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  createRng,
  octMulFloat,
  sedMulFloat,
  fibonacciBlochOrbit,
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

/** True Box-Muller standard Gaussian N(0,1) draw for exact Haar-uniform sampling on S^{d-1}. */
function nextGaussian(rng) {
  const u1 = Math.max(1e-12, rng.nextFloat());
  const u2 = rng.nextFloat();
  return Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2);
}

/** Exact Haar-uniform unit vector on S^{dim-1} via isotropic Gaussian normalization. */
function randHaarUnit(rng, dim) {
  const v = Array.from({ length: dim }, () => nextGaussian(rng));
  const l = Math.hypot(...v) || 1;
  return v.map((x) => x / l);
}

/** 7D octonionic cross product in float64 for Haar-uniform S^6 Monte Carlo integration. */
const FANO_7 = [
  [0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2],
];
function cross7Float(u, v) {
  const r = [0, 0, 0, 0, 0, 0, 0];
  for (const [a, b, c] of FANO_7) {
    r[c] += u[a] * v[b] - u[b] * v[a];
    r[a] += u[b] * v[c] - u[c] * v[b];
    r[b] += u[c] * v[a] - u[a] * v[c];
  }
  return r;
}
function dot7Float(u, v) {
  let s = 0;
  for (let i = 0; i < 7; i++) s += u[i] * v[i];
  return s;
}

const BOOTSTRAP_RESAMPLES = 5000;

function bootstrapCI95(diffs, seed = 99991) {
  const rng = createRng(seed);
  const n = diffs.length;
  const B = BOOTSTRAP_RESAMPLES;
  const means = new Array(B);
  for (let b = 0; b < B; b++) {
    let s = 0;
    for (let i = 0; i < n; i++) s += diffs[rng.nextInt(0, n - 1)];
    means[b] = s / n;
  }
  means.sort((a, b) => a - b);
  return [means[Math.floor(0.025 * B)], means[Math.floor(0.975 * B)]];
}

/** Deterministic Monte Carlo power check for paired one-sided test (n=20, Holm alpha/4 = 0.0025). */
function pairedPowerSim(effectD, n = 20, sims = 2000, seed = 314159) {
  const rng = createRng(seed);
  // Exact critical t_{19, 0.9975} = 3.173739 for one-sided alpha = 0.01 / 4 = 0.0025
  const tCrit = 3.173739;
  let rejects = 0;
  for (let s = 0; s < sims; s++) {
    const x = new Array(n);
    for (let i = 0; i < n; i++) x[i] = effectD + nextGaussian(rng);
    const m = mean(x);
    const sdev = sd(x);
    const tStat = sdev > 0 ? m / (sdev / Math.sqrt(n)) : Infinity;
    if (tStat >= tCrit) rejects++;
  }
  return Number((rejects / sims).toFixed(4));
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

/** Exact paired sign-flip permutation p-value over all 2^20 = 1,048,576 sign assignments. */
function exactPairedSignFlipP(diffs, twoSided = false) {
  const n = diffs.length;
  const obs = diffs.reduce((s, v) => s + v, 0);
  const total = 1 << n;
  const absd = diffs.map((v) => Math.abs(v));
  if (!twoSided && diffs.every((v) => v > 0)) {
    return 1 / total;
  }
  let count = 0;
  const target = twoSided ? Math.abs(obs) : obs;
  function rec(idx, sum) {
    if (idx === n) {
      if (twoSided ? Math.abs(sum) >= target - 1e-12 : sum >= target - 1e-12) count++;
      return;
    }
    rec(idx + 1, sum + absd[idx]);
    rec(idx + 1, sum - absd[idx]);
  }
  rec(0, 0);
  return count / total;
}

// Reference 64-point Fibonacci-spiral spherical grid on S^2 for Bloch covering-radius evaluation (H4)
const S2_GRID = Array.from({ length: 64 }, (_, k) => {
  const y = 1 - (2 * (k + 0.5)) / 64;
  const r = Math.sqrt(Math.max(0, 1 - y * y));
  const phi = k * Math.PI * (3 - Math.sqrt(5));
  return [Math.cos(phi) * r, y, Math.sin(phi) * r];
});

function coveringRadius(pts) {
  let maxDist = 0;
  for (const g of S2_GRID) {
    let bestSq = Infinity;
    for (const p of pts) {
      const dx = g[0] - p[0], dy = g[1] - p[1], dz = g[2] - p[2];
      const d2 = dx * dx + dy * dy + dz * dz;
      if (d2 < bestSq) bestSq = d2;
    }
    const d = Math.sqrt(bestSq);
    if (d > maxDist) maxDist = d;
  }
  return maxDist;
}

// H1 (Pillar I Quantitative Magnitude): Haar-uniform S^15 sedenion norm defect |N(uv) - 1|
//     vs Haar-uniform S^7 octonion preservation control (algebraically 0, floating-point ~1e-16).
// H0_null (Negative Control): Two independent Haar-uniform S^15 sedenion batches (true null: diff = 0).
const h1Treat = [], h1Ctrl = [], h0NullA = [], h0NullB = [];
for (const seed of SEEDS) {
  const rng = createRng(seed);
  let sedErr = 0, octErr = 0, sedErr2 = 0;
  const trials = 250;
  for (let i = 0; i < trials; i++) {
    const u16 = randHaarUnit(rng, 16), v16 = randHaarUnit(rng, 16);
    const p16 = sedMulFloat(u16, v16);
    sedErr += Math.abs(p16.reduce((s, x) => s + x * x, 0) - 1.0);

    const u8 = randHaarUnit(rng, 8), v8 = randHaarUnit(rng, 8);
    const p8 = octMulFloat(u8, v8);
    octErr += Math.abs(p8.reduce((s, x) => s + x * x, 0) - 1.0);

    const u16b = randHaarUnit(rng, 16), v16b = randHaarUnit(rng, 16);
    const p16b = sedMulFloat(u16b, v16b);
    sedErr2 += Math.abs(p16b.reduce((s, x) => s + x * x, 0) - 1.0);
  }
  h1Treat.push(sedErr / trials);
  h1Ctrl.push(octErr / trials);
  h0NullA.push(sedErr / trials);
  h0NullB.push(sedErr2 / trials);
}

// H2 (Pillar II Quantitative Haar Expectation): Haar-uniform S^6 tangent pairs (X, Y perp p)
//     normalized Nijenhuis ||N_J||^2 = 16(1 - <X,Y>^2 - <J_p X, Y>^2)
//     Analytical Haar expectation on S^5 tangent sphere = 16*(1 - 1/6 - 1/6) = 32/3 = 10.666667!
//     Control: complex-collinear Y = J_p X (identically 0).
const h2Treat = [], h2Ctrl = [];
for (const seed of SEEDS) {
  const rng = createRng(seed + 101);
  let sumT = 0, sumC = 0;
  const trials = 250;
  for (let i = 0; i < trials; i++) {
    const p = randHaarUnit(rng, 7);
    const projUnit = () => {
      const a = randHaarUnit(rng, 7);
      const dp = dot7Float(a, p);
      const t = a.map((v, k) => v - dp * p[k]);
      const l = Math.hypot(...t) || 1;
      return t.map((v) => v / l);
    };
    const X = projUnit();
    const Y = projUnit();
    const jx = cross7Float(p, X);
    const xy = dot7Float(X, Y);
    const jxy = dot7Float(jx, Y);
    const njSqT = Math.max(0, 16 * (1 - xy * xy - jxy * jxy));
    const xyC = dot7Float(X, jx);
    const jxyC = dot7Float(jx, jx);
    const njSqC = Math.max(0, 16 * (1 - xyC * xyC - jxyC * jxyC));
    sumT += njSqT;
    sumC += njSqC;
  }
  h2Treat.push(sumT / trials);
  h2Ctrl.push(sumC / trials);
}

// H3 (Pillar V Non-Abelian Coverage): 400-step Fibonacci anyon Bloch voxel coverage
//     vs finite-order Ising/Clifford Majorana braiding control (bounded at <= 6 octahedral poles).
// H4 (Pillar V Two-Arm Stochastic Convergence): Worst-case S^2 covering-radius reduction
//     (100-step minus 400-step covering radius > 0) across 20 paired seeds — BOTH arms stochastic!
const h3Treat = [], h3Ctrl = [], h4ShortRad = [], h4LongRad = [];
for (const seed of SEEDS) {
  const rng = createRng(seed + 202);
  const word400 = Array.from({ length: 400 }, () => rng.nextInt(0, 3));
  const word100 = word400.slice(0, 100);
  const fibPts400 = fibonacciBlochOrbit(word400);
  const fibPts100 = fibonacciBlochOrbit(word100);

  const cells = new Set();
  for (const [x, y, z] of fibPts400) {
    cells.add(`${Math.round(x * 4)},${Math.round(y * 4)},${Math.round(z * 4)}`);
  }
  let st = [0, 0, 1];
  const isingCells = new Set();
  for (const g of word400) {
    if (g === 0) st = [-st[1], st[0], st[2]];
    else if (g === 1) st = [st[0], -st[2], st[1]];
    else if (g === 2) st = [st[1], -st[0], st[2]];
    else st = [st[0], st[2], -st[1]];
    isingCells.add(`${Math.round(st[0] * 4)},${Math.round(st[1] * 4)},${Math.round(st[2] * 4)}`);
  }
  h3Treat.push(cells.size);
  h3Ctrl.push(isingCells.size);

  h4ShortRad.push(coveringRadius(fibPts100));
  h4LongRad.push(coveringRadius(fibPts400));
}

const rawHyps = [
  {
    id: "H1",
    kind: "monte_carlo_magnitude",
    name: "Haar-uniform S^15 sedenion norm defect > Haar-uniform S^7 octonion preservation",
    treat: h1Treat,
    ctrl: h1Ctrl,
    note: "Non-zero sign is algebraically proved in Lean (Theorem 2.3); Monte Carlo estimates exact Haar-uniform defect magnitude on S^15.",
  },
  {
    id: "H2",
    kind: "monte_carlo_magnitude",
    name: "Haar-uniform S^6 Nijenhuis torsion (E=32/3=10.6667) > J_p-collinear zero control",
    treat: h2Treat,
    ctrl: h2Ctrl,
    analytical_expectation: Number((32 / 3).toFixed(6)),
    note: "Positivity is proved universally in Lean (Theorem 3.2); Monte Carlo verifies convergence to exact analytical Haar expectation 32/3.",
  },
  {
    id: "H3",
    kind: "stochastic_vs_finite_group",
    name: "Fibonacci anyon 400-step Bloch voxel coverage > finite Ising/Clifford control",
    treat: h3Treat,
    ctrl: h3Ctrl,
    note: "Empirical finite-horizon manifestation of infinite-order SU(2) braiding vs 6-pole octahedral Clifford subgroup.",
  },
  {
    id: "H4",
    kind: "two_arm_stochastic_convergence",
    name: "Fibonacci 400-step S^2 covering radius strictly smaller than 100-step (reduction > 0)",
    treat: h4ShortRad,
    ctrl: h4LongRad,
    note: "Both arms are genuinely stochastic with nonzero variance; positive diff = radius(100) - radius(400) quantifies empirical density convergence.",
  },
];

const results = rawHyps.map((h) => {
  const diffs = h.treat.map((v, i) => v - h.ctrl[i]);
  const pRaw = exactPairedSignFlipP(diffs, false);
  const ci = bootstrapCI95(diffs);
  const rec = {
    id: h.id,
    kind: h.kind,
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
    note: h.note,
  };
  if (h.analytical_expectation !== undefined) {
    rec.analytical_expectation = h.analytical_expectation;
    rec.ci95_brackets_exact = ci[0] <= h.analytical_expectation && h.analytical_expectation <= ci[1];
  }
  return rec;
});

// Holm-Bonferroni family-wise adjustment (alpha = 0.01) across the 4 confirmatory hypotheses
const sorted = [...results].sort((a, b) => a.p_exact_raw - b.p_exact_raw);
const m = sorted.length;
let prevAdj = 0;
for (let k = 0; k < m; k++) {
  const adj = Math.min(1, Math.max(prevAdj, sorted[k].p_exact_raw * (m - k)));
  sorted[k].p_holm = adj;
  sorted[k].reject_alpha_0_01 = adj < 0.01;
  prevAdj = adj;
}

// Explicit True-Null Negative Control (H0_null): two-sided exact 2^20 permutation test MUST NOT reject!
const nullDiffs = h0NullA.map((v, i) => v - h0NullB[i]);
const nullP = exactPairedSignFlipP(nullDiffs, true);
const nullCI = bootstrapCI95(nullDiffs, 77773);
const negativeControl = {
  id: "H0_null",
  kind: "true_null_negative_control",
  name: "Independent Haar S^15 sedenion batch A vs batch B (two-sided true null: E[diff] = 0)",
  n_pairs: nullDiffs.length,
  batch_a_mean: Number(mean(h0NullA).toFixed(6)),
  batch_a_sd: Number(sd(h0NullA).toFixed(6)),
  batch_b_mean: Number(mean(h0NullB).toFixed(6)),
  batch_b_sd: Number(sd(h0NullB).toFixed(6)),
  diff_mean: Number(mean(nullDiffs).toFixed(6)),
  diff_ci95: nullCI.map((v) => Number(v.toFixed(6))),
  cliffs_delta: Number(cliffsDelta(h0NullA, h0NullB).toFixed(4)),
  hedges_g: Number(hedgesG(h0NullA, h0NullB).toFixed(4)),
  p_exact_two_sided: Number(nullP.toFixed(6)),
  reject_alpha_0_01: nullP < 0.01,
  null_calibration_pass: nullP >= 0.05 && nullCI[0] <= 0 && nullCI[1] >= 0,
};

const preregPath = path.join(ROOT, "docs", "preregistration.md");
const preregSha256 = fs.existsSync(preregPath)
  ? crypto.createHash("sha256").update(fs.readFileSync(preregPath, "utf8").replace(/\r\n/g, "\n")).digest("hex")
  : null;

const report = {
  schema: "octonionica-stats-v3",
  n_seeds: SEEDS.length,
  alpha_fwer: 0.01,
  bootstrap_resamples: BOOTSTRAP_RESAMPLES,
  preregistration_sha256: preregSha256,
  sampler: "Box-Muller isotropic Gaussian Haar-uniform S^{d-1}",
  permutation_method: "Exact 2^20 = 1,048,576 paired sign-flip permutation + Holm-Bonferroni",
  power_analysis: {
    n_pairs: SEEDS.length,
    holm_worst_case_alpha: 0.0025,
    t_crit_df19_one_sided: 3.173739,
    sims_per_effect: 2000,
    power_at_d_0_8: pairedPowerSim(0.8, SEEDS.length, 2000, 314159),
    power_at_d_1_0: pairedPowerSim(1.0, SEEDS.length, 2000, 314160),
    power_at_d_1_2: pairedPowerSim(1.2, SEEDS.length, 2000, 314161),
  },
  hypotheses: results,
  negative_control: negativeControl,
  all_confirmed: results.every((r) => r.reject_alpha_0_01) && negativeControl.null_calibration_pass,
};

const outPath = path.join(ROOT, "results", "stats_eval.json");
const serialized = JSON.stringify(report, null, 2) + "\n";
if (process.argv.includes("--check")) {
  if (!fs.existsSync(outPath)) {
    console.error("FAIL: results/stats_eval.json missing");
    process.exit(1);
  }
  const onDisk = fs.readFileSync(outPath, "utf8").replace(/\r\n/g, "\n");
  if (onDisk !== serialized) {
    console.error("FAIL: results/stats_eval.json differs from live deterministic stats_eval.mjs output");
    process.exit(1);
  }
  console.log("PASS: results/stats_eval.json matches deterministic stats_eval.mjs output identically.");
  process.exit(report.all_confirmed ? 0 : 1);
}
if (process.argv.includes("--write") || !fs.existsSync(outPath)) {
  const outDir = path.join(ROOT, "results");
  fs.mkdirSync(outDir, { recursive: true });
  fs.writeFileSync(outPath, serialized, "utf8");
}
console.log(JSON.stringify(report, null, 2));
if (!report.all_confirmed) process.exit(1);
