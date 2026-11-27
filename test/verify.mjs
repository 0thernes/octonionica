// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA Core Unit, Integration, Regression & Rust Differential Oracle Tests

import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import {
  FANO_TRIPLES,
  octOf,
  octBasis,
  octZero,
  octAdd,
  octSmul,
  octMul,
  octConj,
  octNormSq,
  octEq,
  octAssoc,
  sedMul,
  sedNormSq,
  sedIsZero,
  SED_ZERO_DIV_U,
  SED_ZERO_DIV_V,
  sedAnnihilatorBasis,
  v7Of,
  v7Cross,
  v7Dot,
  v7NormSq,
  v7Phi3,
  v7Jacobi,
  v7Smul,
  v7Eq,
  v7ToOct,
  v7OfOct,
  g2DerivA,
  g2DerivB,
  s6NablaJ,
  s6Nijenhuis,
  s6NijenhuisExpectedNormSq,
  albertZero,
  albertId,
  albertAdd,
  albertSmul,
  albertEq,
  albertMul2,
  albertTrace,
  albertQuadFormS,
  albertDet,
  albertAdjoint,
  albertOp2Point,
  albertEigenvalues,
  enumerateTwoE8Roots,
  e8PetrieProjection3D,
  golayWeightHistogram,
  isInLeech24,
  ramanujanTauTable,
  sigmaPowBig,
  fibonacciAnyonMatrices,
  mat2Mul,
  mat2Dag,
  FIB_METRIC_H,
  mat2Eq,
  mat2Scale,
  mat2Tr,
  mat2Det,
  MAT2_ID,
  cycPow,
  cycOfGolden,
  cycEq,
  isMarkovTriple,
  fibBig,
  pellBig,
  generateMarkovTree,
  createRng,
} from "../src/engine/octonionica-core.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, "..");

let passed = 0;
function test(name, fn) {
  fn();
  passed++;
  console.log(`  [PASS] ${name}`);
}

console.log("Running OCTONIONICA core test suite...");

test("Pillar I: Fano Octonions Degen-Graves 8-square, Moufang & strict non-associativity", () => {
  assert.equal(FANO_TRIPLES.length, 7);
  const a = octOf([1, 2, -1, 3, 0, -2, 1, 4]);
  const b = octOf([2, -1, 4, 0, 3, 1, -2, 1]);
  const c = octOf([-1, 1, 2, -3, 1, 2, 0, -1]);
  assert.equal(octNormSq(octMul(a, b)), octNormSq(a) * octNormSq(b));
  assert.ok(octEq(octMul(c, octMul(a, octMul(c, b))), octMul(octMul(octMul(c, a), c), b)));
  assert.ok(octEq(octMul(octMul(octMul(a, c), b), c), octMul(a, octMul(c, octMul(b, c)))));
  assert.ok(octEq(octMul(octMul(c, a), octMul(b, c)), octMul(c, octMul(octMul(a, b), c))));
  assert.ok(octEq(octAssoc(octBasis(1), octBasis(2), octBasis(3)), octSmul(-2, octBasis(6))));
});

test("Pillar I: 16D Sedenion explicit zero-divisor collapse & infinite 2-parameter family", () => {
  assert.equal(sedNormSq(SED_ZERO_DIV_U), 2n);
  assert.equal(sedNormSq(SED_ZERO_DIV_V), 2n);
  assert.ok(sedIsZero(sedMul(SED_ZERO_DIV_U, SED_ZERO_DIV_V)));
  for (const [c, d] of [[3n, -7n], [-11n, 13n], [100n, 200n]]) {
    const u = { lo: octSmul(c, octBasis(1)), hi: octSmul(c, octBasis(2)) };
    const v = { lo: octSmul(d, octBasis(3)), hi: octSmul(d, octBasis(6)) };
    assert.ok(!sedIsZero(u) && !sedIsZero(v));
    assert.ok(sedIsZero(sedMul(u, v)));
  }
});

test("Pillar II: 7D cross product, G2 3-form, Malcev-Jacobi defect & non-commuting g2 derivations", () => {
  const u = v7Of([1, -2, 3, 0, 1, -1, 2]);
  const v = v7Of([2, 1, -1, 4, 0, 2, -1]);
  const w = v7Of([-1, 3, 2, -2, 1, 1, 0]);
  assert.equal(v7NormSq(v7Cross(u, v)), v7NormSq(u) * v7NormSq(v) - v7Dot(u, v) * v7Dot(u, v));
  assert.equal(v7Phi3(u, v, w), -v7Phi3(v, u, w));
  assert.equal(v7Phi3(u, v, w), v7Phi3(v, w, u));
  const lhs = v7Smul(2, v7Jacobi(u, v, w));
  const rhs = v7Smul(-3, v7OfOct(octAssoc(v7ToOct(u), v7ToOct(v), v7ToOct(w))));
  assert.ok(v7Eq(lhs, rhs));
  const x = octOf([1, 2, 3, 4, 5, 6, 7, 8]);
  const y = octOf([8, -1, 2, -3, 4, -5, 6, -7]);
  assert.ok(octEq(g2DerivA(octMul(x, y)), octAdd(octMul(g2DerivA(x), y), octMul(x, g2DerivA(y)))));
  assert.ok(octEq(g2DerivB(octMul(x, y)), octAdd(octMul(g2DerivB(x), y), octMul(x, g2DerivB(y)))));
  assert.ok(!octEq(g2DerivA(g2DerivB(octBasis(3))), g2DerivB(g2DerivA(octBasis(3)))));
});

test("Pillar II: S^6 strictly Nearly Kahler & Universal Constant-Norm Nijenhuis Obstruction", () => {
  const p = v7Of([1, 0, 0, 0, 0, 0, 0]);
  const X = v7Of([0, 1, 0, 0, 0, 0, 0]);
  const Y = v7Of([0, 0, 1, 0, 0, 0, 0]);
  assert.ok(v7Eq(s6NablaJ(p, X, X), v7Of([0, 0, 0, 0, 0, 0, 0])));
  const nj = s6Nijenhuis(p, X, Y);
  assert.equal(v7NormSq(nj), 16n);
  assert.equal(v7NormSq(nj), s6NijenhuisExpectedNormSq(p, X, Y));
  // Complex-collinear control Y = J_p X must vanish identically!
  const jx = v7Cross(p, X);
  assert.equal(v7NormSq(s6Nijenhuis(p, X, jx)), 0n);
});

test("Pillar III: 27D Albert Jordan Algebra Freudenthal adjoint, Cubic Cayley-Hamilton & OP^2", () => {
  const X = { a1: 1n, a2: -2n, a3: 3n, u1: octBasis(1), u2: octBasis(2), u3: octBasis(3) };
  const Y = { a1: 2n, a2: 1n, a3: -1n, u1: octBasis(4), u2: octBasis(5), u3: octBasis(6) };
  assert.ok(albertEq(albertMul2(X, Y), albertMul2(Y, X)));
  assert.ok(albertEq(albertMul2(X, albertAdjoint(X)), albertSmul(2n * albertDet(X), albertId())));
  const X2 = albertMul2(X, X);
  const X3 = albertMul2(X, X2);
  const ch = albertAdd(
    albertAdd(X3, albertSmul(-2n * albertTrace(X), X2)),
    albertAdd(albertSmul(4n * albertQuadFormS(X), X), albertSmul(-4n * albertDet(X), albertId())),
  );
  assert.ok(albertEq(ch, albertZero()));
  assert.ok(albertEq(albertMul2(albertMul2(X2, Y), X), albertMul2(X2, albertMul2(Y, X))));
  const P = albertOp2Point(octOf([1, 1, 0, 0, 0, 0, 0, 0]), octOf([1, 0, 2, 0, 0, 0, 0, 0]));
  assert.ok(albertEq(albertAdjoint(P), albertZero()));
  assert.equal(albertDet(P), 0n);
  assert.ok(albertEq(albertMul2(P, P), albertSmul(2n * albertTrace(P), P)));
  const eigs = albertEigenvalues(P);
  assert.ok(Math.abs(eigs[0]) < 1e-9 && Math.abs(eigs[1]) < 1e-9 && Math.abs(eigs[2] - 8) < 1e-9);
});

test("Pillar IV: E8 240 roots, Golay [24,12,8] exact weights, Leech 196560 & Ramanujan tau mod 691", () => {
  const roots = enumerateTwoE8Roots();
  assert.equal(roots.length, 240);
  const h = golayWeightHistogram();
  assert.deepEqual(h, { 0: 1, 8: 759, 12: 2576, 16: 759, 24: 1 });
  assert.equal(128 * h[8] + 24 * 4096 + 4 * ((24 * 23) / 2), 196560);
  const tau = ramanujanTauTable(40);
  assert.equal(tau[1], 1n);
  assert.equal(tau[2], -24n);
  assert.equal(tau[3], 252n);
  assert.equal(tau[12], -370944n);
  for (let n = 1; n <= 40; n++) {
    assert.notEqual(tau[n], 0n);
    assert.equal((tau[n] - sigmaPowBig(11, n)) % 691n, 0n);
  }
});

test("Pillar V: Fibonacci Anyons F^2=I, Hexagon 1&2, Yang-Baxter & Galois infinite order", () => {
  const { F, R, RInv, sigma1, sigma2, W, z } = fibonacciAnyonMatrices();
  assert.ok(mat2Eq(mat2Mul(F, F), MAT2_ID));
  assert.ok(mat2Eq(mat2Mul(mat2Mul(R, F), R), mat2Scale(cycPow(z, 6), mat2Mul(mat2Mul(F, RInv), F))));
  assert.ok(mat2Eq(mat2Mul(mat2Mul(RInv, F), RInv), mat2Scale(cycPow(z, 4), mat2Mul(mat2Mul(F, R), F))));
  assert.ok(mat2Eq(mat2Mul(mat2Mul(sigma1, sigma2), sigma1), mat2Mul(mat2Mul(sigma2, sigma1), sigma2)));
  assert.ok(cycEq(mat2Det(W), [1n, 0n, 0n, 0n]));
  assert.ok(cycEq(mat2Tr(W), cycOfGolden([2n, -1n])));
  let Wk = MAT2_ID;
  for (let k = 1; k <= 25; k++) {
    Wk = mat2Mul(Wk, W);
    assert.ok(!mat2Eq(Wk, MAT2_ID), `W^${k} must not equal I_2`);
  }
});

test("Pillar VI: Markov Cubic Tree Fibonacci/Pell branches, forbidden residues & uniqueness", () => {
  for (let k = 0; k <= 8; k++) {
    assert.ok(isMarkovTriple(1n, fibBig(2 * k + 1), fibBig(2 * k + 3)));
    assert.ok(isMarkovTriple(2n, pellBig(2 * k + 1), pellBig(2 * k + 3)));
  }
  const tree = generateMarkovTree(100000n);
  assert.ok(tree.uniqueAll);
  assert.ok(tree.triples.length >= 20);
  for (const [x, y, z] of tree.triples) {
    assert.ok(isMarkovTriple(x, y, z));
    assert.notEqual(x % 3n, 0n);
    assert.notEqual(y % 3n, 0n);
    assert.notEqual(z % 3n, 0n);
    assert.notEqual(x % 4n, 3n);
    assert.notEqual(y % 4n, 3n);
    assert.notEqual(z % 4n, 3n);
  }
});

test("Negative-input domain guards raise RangeError on malformed arguments", () => {
  assert.throws(() => octOf([1, 2, 3]), RangeError);
  assert.throws(() => octBasis(8), RangeError);
  assert.throws(() => octBasis(-1), RangeError);
  assert.throws(() => v7Of([1, 2]), RangeError);
  assert.throws(() => ramanujanTauTable(0), RangeError);
  assert.throws(() => generateMarkovTree(0n), RangeError);
  assert.throws(() => createRng(1).nextInt(5, 2), RangeError);
  assert.throws(() => cycPow([1n, 0n, 0n, 0n], -1), RangeError);
  assert.throws(() => sigmaPowBig(-1, 5), RangeError);
  assert.throws(() => sigmaPowBig(3, 0), RangeError);
  assert.throws(() => fibBig(-1), RangeError);
  assert.throws(() => pellBig(-1), RangeError);
  assert.throws(() => isInLeech24([0, 0, 0]), RangeError);
});

test("v1.3.0 closures: 4D sedenion annihilator, exact 8x30 E8 Coxeter-Petrie, Leech 24D, U(2) unitarity & Hurwitz", () => {
  // M5: 4D unimodular annihilator basis
  for (const b of sedAnnihilatorBasis()) {
    assert.ok(sedIsZero(sedMul(SED_ZERO_DIV_U, b)));
  }
  // True E8 Coxeter-Petrie projection: 240 roots form EXACTLY 8 concentric 30-gons (< 1e-11)!
  const petrie = e8PetrieProjection3D(0);
  assert.equal(petrie.length, 240);
  const rings = new Map();
  for (const pt of petrie) {
    const r = Math.hypot(pt.x, pt.y);
    let matched = null;
    for (const key of rings.keys()) {
      if (Math.abs(key - r) < 1e-11) {
        matched = key;
        break;
      }
    }
    if (matched === null) rings.set(r, 1);
    else rings.set(matched, rings.get(matched) + 1);
  }
  assert.equal(rings.size, 8, `Expected exactly 8 Coxeter-Petrie rings, got ${rings.size}`);
  for (const cnt of rings.values()) {
    assert.equal(cnt, 30, `Every Coxeter-Petrie orbit must have size 30, got ${cnt}`);
  }
  // M7: Conway 24D Leech witnesses
  const v42 = new Array(24).fill(0); v42[0] = 4; v42[1] = 4;
  const v31 = new Array(24).fill(1); v31[0] = -3;
  assert.ok(isInLeech24(v42));
  assert.ok(isInLeech24(v31));
  const vBad = new Array(24).fill(0); vBad[0] = 4;
  assert.equal(isInLeech24(vBad), false);
  // M9: Exact Hermitian U(2) unitarity M^* H M = H
  const { F, R, sigma1, sigma2, W } = fibonacciAnyonMatrices();
  for (const M of [F, R, sigma1, sigma2, W]) {
    assert.ok(mat2Eq(mat2Mul(mat2Mul(mat2Dag(M), FIB_METRIC_H), M), FIB_METRIC_H));
  }
});

test("Regression: Octonion associator sign [e1,e2,e3] = -2*e6 and Sedenion conjugation order", () => {
  const assoc = octAssoc(octBasis(1), octBasis(2), octBasis(3));
  assert.equal(assoc[6], -2n);
  assert.equal(octConj(octMul(octBasis(1), octBasis(2)))[4], -1n);
});

const exeName = process.platform === "win32" ? "octonionica-native.exe" : "octonionica-native";
const binPath = path.join(ROOT, "native", "target", "release", exeName);
if (fs.existsSync(binPath)) {
  test("Cross-language Rust differential oracle parity (live binary verified)", () => {
    const out = JSON.parse(execFileSync(binPath, ["audit"], { encoding: "utf8" }));
    assert.equal(out.status, "PASS");
    assert.equal(out.pillar1_octonions_sedenions.oct_nonassociative_2e6, true);
    assert.equal(out.pillar2_g2_s6_nijenhuis.s6_unit_nijenhuis_norm_sq, 16);
    assert.equal(out.pillar3_albert_jordan.cubic_cayley_hamilton_zero, true);
    assert.equal(out.pillar4_e8_golay_ramanujan.e8_cartan_det, 1);
    assert.equal(out.pillar4_e8_golay_ramanujan.leech_kissing_number, 196560);
    assert.equal(out.pillar4_e8_golay_ramanujan.tau_12, -370944);
    assert.equal(out.pillar5_fibonacci_anyons.infinite_order_and_trace_1_to_40, true);
    assert.equal(out.pillar6_markov_tree.uniqueness_verified_up_to_bound, true);
  });
} else if (process.env.REQUIRE_RUST_ORACLE === "1") {
  throw new Error(`REQUIRE_RUST_ORACLE=1 set, but compiled Rust binary not found at ${binPath}`);
} else {
  console.log("  [SKIP] Cross-language Rust differential oracle parity (binary not built in this job; verified in rust-oracle job)");
}

console.log(`ALL ${passed} executed core tests PASSED.`);
