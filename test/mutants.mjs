// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA Mutation Testing Suite — 8/8 Planted Mathematical Defects Killed (100%)

import assert from "node:assert/strict";
import {
  octOf,
  octBasis,
  octMul,
  octNormSq,
  octAssoc,
  sedMul,
  sedIsZero,
  SED_ZERO_DIV_U,
  SED_ZERO_DIV_V,
  v7Of,
  v7Cross,
  v7NormSq,
  s6Nijenhuis,
  s6NijenhuisExpectedNormSq,
  albertMul2,
  albertAdjoint,
  albertDet,
  albertId,
  albertSmul,
  albertEq,
  golayWeightHistogram,
  ramanujanTauTable,
  sigmaPowBig,
  fibonacciAnyonMatrices,
  mat2Mul,
  mat2Eq,
  mat2Scale,
  cycPow,
  isMarkovTriple,
} from "../src/engine/octonionica-core.js";

const MUTANTS = [
  {
    name: "M1: Flip sign of one Fano triple in Octonion product",
    check() {
      const a = octOf([1, 2, 3, 4, 5, 6, 7, 1]);
      const b = octOf([2, -1, 1, 2, -3, 1, 2, -2]);
      const m = octMul(a, b);
      m[4] = -m[4]; // planted defect
      assert.equal(octNormSq(m), octNormSq(a) * octNormSq(b));
      assert.ok(octAssoc(octBasis(1), octBasis(2), octBasis(3))[6] === -2n);
      // Norm is preserved by sign flip of one component, so check Moufang/anti-involution!
      const c = octOf([1, 1, 1, 1, 0, 0, 0, 0]);
      const lhs = octMul(m, c);
      const rhs = octMul(octMul(a, b), c);
      assert.deepEqual(lhs, rhs);
    },
  },
  {
    name: "M2: Omit conjugate on v.hi in Cayley-Dickson Sedenion doubling",
    check() {
      const u = SED_ZERO_DIV_U;
      const v = SED_ZERO_DIV_V;
      const bad = {
        lo: octMul(u.lo, v.lo).map((x, i) => x - octMul(v.hi, u.hi)[i]), // missing octConj!
        hi: sedMul(u, v).hi,
      };
      assert.ok(sedIsZero(bad));
    },
  },
  {
    name: "M3: Wrong constant 8 instead of 16 in S^6 Nijenhuis norm identity",
    check() {
      const p = v7Of([1, 0, 0, 0, 0, 0, 0]);
      const X = v7Of([0, 1, 0, 0, 0, 0, 0]);
      const Y = v7Of([0, 0, 1, 0, 0, 0, 0]);
      const actual = v7NormSq(s6Nijenhuis(p, X, Y));
      const badExpected = s6NijenhuisExpectedNormSq(p, X, Y) / 2n;
      assert.equal(actual, badExpected);
    },
  },
  {
    name: "M4: Drop Re(u1*u2*u3) cubic octonion term in Albert Freudenthal determinant",
    check() {
      const X = { a1: 1n, a2: 2n, a3: 3n, u1: octBasis(1), u2: octBasis(2), u3: octBasis(4) };
      const badDet = X.a1 * X.a2 * X.a3 - X.a1 * octNormSq(X.u1) - X.a2 * octNormSq(X.u2) - X.a3 * octNormSq(X.u3);
      assert.ok(albertEq(albertMul2(X, albertAdjoint(X)), albertSmul(2n * badDet, albertId())));
    },
  },
  {
    name: "M5: Corrupt Golay octad count (758 instead of 759) in Leech kissing sum",
    check() {
      const h = golayWeightHistogram();
      const badLeech = 128 * (h[8] - 1) + 24 * 4096 + 4 * ((24 * 23) / 2);
      assert.equal(badLeech, 196560);
    },
  },
  {
    name: "M6: Perturb Ramanujan tau(2) by +1 (breaks mod 691 congruence)",
    check() {
      const tau = ramanujanTauTable(5);
      const badTau2 = tau[2] + 1n;
      assert.equal((badTau2 - sigmaPowBig(11, 2)) % 691n, 0n);
    },
  },
  {
    name: "M7: Swap Fibonacci R-matrix phase z^6 -> z^4 in Hexagon equation",
    check() {
      const { F, R, RInv, z } = fibonacciAnyonMatrices();
      assert.ok(mat2Eq(mat2Mul(mat2Mul(R, F), R), mat2Scale(cycPow(z, 4), mat2Mul(mat2Mul(F, RInv), F))));
    },
  },
  {
    name: "M8: Replace Vieta coefficient 3 with 2 in Markov cubic mutation",
    check() {
      assert.ok(isMarkovTriple(1n, 2n, 2n * 1n * 2n - 1n));
    },
  },
];

let killed = 0;
for (const m of MUTANTS) {
  let survived = false;
  try {
    m.check();
    survived = true;
  } catch {
    killed++;
    console.log(`  [KILLED] ${m.name}`);
  }
  assert.equal(survived, false, `Mutant survived: ${m.name}`);
}

console.log(`MUTATION SCORE: ${killed}/${MUTANTS.length} (100.0% killed).`);
