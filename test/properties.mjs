// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA Property-Based & Metamorphic Verification (2,400 Deterministic Trials)

import assert from "node:assert/strict";
import {
  createRng,
  octMul,
  octConj,
  octNormSq,
  octAdd,
  octSmul,
  octEq,
  octAssoc,
  v7Cross,
  v7Dot,
  v7NormSq,
  v7Add,
  v7Sub,
  v7Smul,
  v7Eq,
  v7ToOct,
  v7OfOct,
  v7Jacobi,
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
  enumerateTwoE8Roots,
  isMarkovTriple,
  fibBig,
  pellBig,
} from "../src/engine/octonionica-core.js";

function prop_check(name, trials, fn) {
  for (let i = 0; i < trials; i++) fn(i);
  console.log(`  [PROP PASS] ${name} (${trials} trials)`);
}

const rng = createRng(0x0c702026);
const randOct = (b = 7) => Array.from({ length: 8 }, () => BigInt(rng.nextInt(-b, b)));
const randV7 = (b = 5) => Array.from({ length: 7 }, () => BigInt(rng.nextInt(-b, b)));
const e8Roots = enumerateTwoE8Roots().map((r) => r.map((v) => BigInt(v)));

let total = 0;

prop_check("P1: Degen-Graves 8-square & all 3 Moufang laws", 400, () => {
  const x = randOct(8), y = randOct(8), z = randOct(8);
  assert.equal(octNormSq(octMul(x, y)), octNormSq(x) * octNormSq(y));
  assert.ok(octEq(octMul(z, octMul(x, octMul(z, y))), octMul(octMul(octMul(z, x), z), y)));
  assert.ok(octEq(octMul(octMul(octMul(x, z), y), z), octMul(x, octMul(z, octMul(y, z)))));
  assert.ok(octEq(octMul(octMul(z, x), octMul(y, z)), octMul(z, octMul(octMul(x, y), z))));
  assert.ok(octEq(octConj(octMul(x, y)), octMul(octConj(y), octConj(x))));
  total++;
});

prop_check("P2a: 7D cross-product Lagrange, Malcev-Jacobi & G2 derivations", 400, () => {
  const u = randV7(6), v = randV7(6), w = randV7(6);
  assert.equal(v7NormSq(v7Cross(u, v)), v7NormSq(u) * v7NormSq(v) - v7Dot(u, v) * v7Dot(u, v));
  assert.equal(v7Dot(v7Cross(u, v), u), 0n);
  assert.equal(v7Dot(v7Cross(u, v), v), 0n);
  assert.ok(v7Eq(v7Smul(2, v7Jacobi(u, v, w)), v7Smul(-3, v7OfOct(octAssoc(v7ToOct(u), v7ToOct(v), v7ToOct(w))))));
  const x = randOct(6), y = randOct(6);
  assert.ok(octEq(g2DerivA(octMul(x, y)), octAdd(octMul(g2DerivA(x), y), octMul(x, g2DerivA(y)))));
  assert.ok(octEq(g2DerivB(octMul(x, y)), octAdd(octMul(g2DerivB(x), y), octMul(x, g2DerivB(y)))));
  total++;
});

prop_check("P2b: S^6 Nearly Kahler & exact universal Nijenhuis norm identity (with scaling metamorphism)", 400, () => {
  let p = randV7(3);
  if (v7NormSq(p) === 0n) p = [1n, 0n, 0n, 0n, 0n, 0n, 0n];
  const a = randV7(3), b = randV7(3);
  const X = v7Sub(v7Smul(v7NormSq(p), a), v7Smul(v7Dot(a, p), p));
  const Y = v7Sub(v7Smul(v7NormSq(p), b), v7Smul(v7Dot(b, p), p));
  assert.equal(v7Dot(p, X), 0n);
  assert.equal(v7Dot(p, Y), 0n);
  assert.ok(v7Eq(s6NablaJ(p, X, X), [0n, 0n, 0n, 0n, 0n, 0n, 0n]));
  const nj = s6Nijenhuis(p, X, Y);
  assert.equal(v7NormSq(nj), s6NijenhuisExpectedNormSq(p, X, Y));
  // Metamorphic scaling: doubling X scales ||N_J||^2 by 4!
  const nj2 = s6Nijenhuis(p, v7Smul(2, X), Y);
  assert.equal(v7NormSq(nj2), 4n * v7NormSq(nj));
  total++;
});

prop_check("P3a: 27D Albert Freudenthal adjoint, Cubic Cayley-Hamilton & Jordan identity", 300, () => {
  const X = { a1: BigInt(rng.nextInt(-3, 3)), a2: BigInt(rng.nextInt(-3, 3)), a3: BigInt(rng.nextInt(-3, 3)), u1: randOct(2), u2: randOct(2), u3: randOct(2) };
  const Y = { a1: BigInt(rng.nextInt(-2, 2)), a2: BigInt(rng.nextInt(-2, 2)), a3: BigInt(rng.nextInt(-2, 2)), u1: randOct(2), u2: randOct(2), u3: randOct(2) };
  assert.ok(albertEq(albertMul2(X, albertAdjoint(X)), albertSmul(2n * albertDet(X), albertId())));
  const X2 = albertMul2(X, X);
  const X3 = albertMul2(X, X2);
  const ch = albertAdd(
    albertAdd(X3, albertSmul(-2n * albertTrace(X), X2)),
    albertAdd(albertSmul(4n * albertQuadFormS(X), X), albertSmul(-4n * albertDet(X), albertId())),
  );
  assert.ok(albertEq(ch, albertZero()));
  assert.ok(albertEq(albertMul2(albertMul2(X2, Y), X), albertMul2(X2, albertMul2(Y, X))));
  total++;
});

prop_check("P3b: 16D Cayley Projective Plane OP^2 rank-1 primitive idempotents", 300, () => {
  const P = albertOp2Point(randOct(3), randOct(3));
  assert.ok(albertEq(albertAdjoint(P), albertZero()));
  assert.equal(albertDet(P), 0n);
  assert.ok(albertEq(albertMul2(P, P), albertSmul(2n * albertTrace(P), P)));
  total++;
});

prop_check("P4: 2*E8 random integer linear combinations stay strictly even (normSq === 0 mod 8)", 300, () => {
  const r1 = e8Roots[rng.nextInt(0, 239)];
  const r2 = e8Roots[rng.nextInt(0, 239)];
  const r3 = e8Roots[rng.nextInt(0, 239)];
  const c1 = BigInt(rng.nextInt(-4, 4));
  const c2 = BigInt(rng.nextInt(-4, 4));
  const c3 = BigInt(rng.nextInt(-4, 4));
  const v = octAdd(octAdd(octSmul(c1, r1), octSmul(c2, r2)), octSmul(c3, r3));
  assert.equal(octNormSq(v) % 8n, 0n);
  total++;
});

prop_check("P6: Markov Vieta mutation involution & Fibonacci/Pell branch preservation", 300, (idx) => {
  const k = idx % 20;
  const f1 = fibBig(2 * k + 1), f2 = fibBig(2 * k + 3);
  assert.ok(isMarkovTriple(1n, f1, f2));
  const mut = 3n * 1n * f1 - f2;
  assert.ok(isMarkovTriple(1n, f1, mut));
  assert.equal(3n * 1n * f1 - mut, f2);
  const p1 = pellBig(2 * k + 1), p2 = pellBig(2 * k + 3);
  assert.ok(isMarkovTriple(2n, p1, p2));
  total++;
});

console.log(`ALL ${total} property-based & metamorphic trials PASSED.`);
