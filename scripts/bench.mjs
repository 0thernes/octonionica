// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA Hardware-Tagged Interactive Kernel Benchmarks (5 Budgets)
// Side-effect-free by default; pass `--write` to update results/benchmarks.json.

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
  let sink = 0n;
  for (let i = 0; i < Math.min(20, iters); i++) sink ^= BigInt(fn(i) ? 1 : 0);
  const times = [];
  for (let r = 0; r < 15; r++) {
    const t0 = performance.now();
    for (let i = 0; i < iters; i++) sink ^= BigInt(fn(i + r * iters) ? 1 : 0);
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
    _sink: Number(sink),
  };
}

const a = octOf([1, 2, -1, 3, 0, -2, 1, 4]);
const b = octOf([2, -1, 4, 0, 3, 1, -2, 1]);
const p = v7Of([1, 0, 0, 0, 0, 0, 0]);
const X = v7Of([0, 1, 0, 0, 0, 0, 0]);
const word256 = Array.from({ length: 256 }, (_, i) => i & 3);

const kernels = [
  timeKernel("oct_mul_1000x_exact_bigint", 35.0, 10, (k) => {
    let acc = [a[0] + BigInt(k & 7), ...a.slice(1)];
    for (let i = 0; i < 1000; i++) acc = octMul(acc, b);
    return acc[0];
  }),
  timeKernel("s6_nijenhuis_100x_exact_bigint", 8.0, 20, (k) => {
    let acc = 0n;
    for (let i = 0; i < 100; i++) {
      const Y = [0n, 0n, BigInt(1 + ((i + k) & 3)), BigInt((i + k) & 1), 0n, 0n, 0n];
      acc += s6Nijenhuis(p, X, Y)[0];
    }
    return acc;
  }),
  timeKernel("albert_27d_freudenthal_adjoint_20x", 10.0, 20, (k) => {
    let acc = 0n;
    for (let i = 0; i < 20; i++) {
      const alb = { a1: BigInt(1 + ((i + k) & 3)), a2: -2n, a3: 3n, u1: octBasis(1), u2: octBasis(2), u3: octBasis(3) };
      acc += albertMul2(alb, albertAdjoint(alb)).a1;
    }
    return acc;
  }),
  timeKernel("e8_240_petrie_3d_frame", 4.0, 50, (k) => e8PetrieProjection3D(0.5 + 0.001 * (k & 15)).length),
  timeKernel("fibonacci_256_braid_and_markov_20k", 8.0, 20, () => {
    const pts = fibonacciBlochOrbit(word256);
    const tree = generateMarkovTree(20000n);
    return pts.length + tree.triples.length;
  }),
].map(({ _sink, ...rest }) => rest);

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

if (process.argv.includes("--write")) {
  fs.mkdirSync(path.join(ROOT, "results"), { recursive: true });
  fs.writeFileSync(path.join(ROOT, "results", "benchmarks.json"), JSON.stringify(report, null, 2) + "\n", "utf8");
}
console.log(JSON.stringify(report, null, 2));
if (!report.all_within_budget) process.exit(1);
