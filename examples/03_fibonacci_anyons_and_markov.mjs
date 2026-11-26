// SPDX-License-Identifier: Apache-2.0
import {
  fibonacciAnyonMatrices, mat2Mul, mat2Eq, mat2Tr, goldenMul, goldenSub, generateMarkovTree,
} from "../src/engine/octonionica-core.js";

console.log("=== Example 03: Fibonacci Anyons over Z[zeta_10] & Markov Cubic Tree ===");
const { sigma1, sigma2, W } = fibonacciAnyonMatrices();
console.log("Artin B_3 Yang-Baxter (s1 s2 s1 == s2 s1 s2):", mat2Eq(mat2Mul(mat2Mul(sigma1, sigma2), sigma1), mat2Mul(mat2Mul(sigma2, sigma1), sigma2)));
console.log("Exact Tr(W = s1 s2^-1) in Z[zeta_10]:", mat2Tr(W).map(String));
let cPrev = [2n, 0n], cCurr = [1n, 1n];
for (let k = 1; k <= 6; k++) {
  console.log(`  k=${k}: Galois-conjugated trace sigma(Tr(W^k)) = ${cCurr[0]} + ${cCurr[1]}*phi`);
  const next = goldenSub(goldenMul([1n, 1n], cCurr), cPrev);
  cPrev = cCurr;
  cCurr = next;
}
const tree = generateMarkovTree(5000n);
console.log(`Markov triples <= 5000: ${tree.triples.length} triples, 100% unique: ${tree.uniqueAll}`);
console.log("First 8 triples:", tree.triples.slice(0, 8).map((t) => `(${t.join(",")})`).join(" "));
