// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA Hardware-Tagged Interactive Kernel Benchmarks (5 Budgets)

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";
import {
  octMul,
  octOf,
  v7Of,
  s6Nijenhuis,
  albertMul2,
  albertAdjoint,
  octBasis,
  e8PetrieProjection3D,
  fibonacciBlochOrbit,
  generateMarkovTree,
} from "../src/engine/octonionica-core.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, "..");

function timeKernel(name, budgetMs, iters, fn) {
  // Warmup
  for (let i = 0; i < Math.min(20, iters); i++) fn();
  const times = [];
  for (let r = 0; r < 15; r++) {
    const t0 = performance.now();
    for (let i = 0; i < iters; i++) fn();
    times.push((performance.now() - t0) / iters);
  }
  times.sort((a, b) => a - b);
  const median = times[Math.floor(times.length / 2)];
  const p95 = times[Math.min(times.length - 1, Math.floor(times.length * 0.95))];
  return {
    name,
    budget_ms: budgetMs,
    median_ms: Number(median.toFixed(4)),
    p95_ms: Number(p95.toFixed(4)),
    pass: median <= budgetMs,
  };
}

const a = octOf([1, 2, -1, 3, 0, -2, 1, 4]);
const b = octOf([2, -1, 4, 0, 3, 1, -2, 1]);
const p = v7Of([1, 0, 0, 0, 0, 0, 0]);
const X = v7Of([0, 1, 0, 0, 0, 0, 0]);
const Y = v7Of([0, 0, 1, 0, 0, 0, 0]);
const alb = { a1: 1n, a2: -2n, a3: 3n, u1: octBasis(1), u2: octBasis(2), u3: octBasis(3) };
const word256 = Array.from({ length: 256 }, (_, i) => i & 3);

const kernels = [
  timeKernel("oct_mul_1000x_exact_bigint", 10.0, 10, () => {
    let acc = a;
    for (let i = 0; i < 1000; i++) acc = octMul(acc, b);
    return acc;
  }),
  timeKernel("s6_nijenhuis_100x_exact_bigint", 8.0, 20, () => {
    let last = X;
    for (let i = 0; i < 100; i++) last = s6Nijenhuis(p, X, Y);
    return last;
  }),
  timeKernel("albert_27d_freudenthal_adjoint_20x", 10.0, 20, () => {
    let out = alb;
    for (let i = 0; i < 20; i++) out = albertMul2(alb, albertAdjoint(alb));
    return out;
  }),
  timeKernel("e8_240_petrie_3d_frame", 4.0, 50, () => e8PetrieProjection3D(0.5)),
  timeKernel("fibonacci_256_braid_and_markov_20k", 8.0, 20, () => {
    const pts = fibonacciBlochOrbit(word256);
    const tree = generateMarkovTree(20000n);
    return pts.length + tree.triples.length;
  }),
];

const report = {
  schema: "octonionica-bench-v1",
  hardware: {
    cpu: os.cpus()[0]?.model || "unknown",
    cores: os.cpus().length,
    platform: `${process.platform}-${process.arch}`,
    node: process.version,
  },
  kernels,
  all_within_budget: kernels.every((k) => k.pass),
};

fs.mkdirSync(path.join(ROOT, "results"), { recursive: true });
fs.writeFileSync(path.join(ROOT, "results", "benchmarks.json"), JSON.stringify(report, null, 2) + "\n", "utf8");
console.log(JSON.stringify(report, null, 2));
if (!report.all_within_budget) process.exit(1);
