// SPDX-License-Identifier: Apache-2.0
import {
  enumerateTwoE8Roots, golayWeightHistogram, ramanujanTauTable, sigmaPowBig,
} from "../src/engine/octonionica-core.js";

console.log("=== Example 02: E8 240 Roots, Extended Golay [24,12,8], Leech 196,560 & Ramanujan tau ===");
const roots = enumerateTwoE8Roots();
const hist = golayWeightHistogram();
const leech = 128 * hist[8] + 24 * 4096 + 4 * ((24 * 23) / 2);
const tau = ramanujanTauTable(12);
console.log(`E8 minimal root count: ${roots.length} (112 integer + 128 spinor)`);
console.log("Extended Binary Golay [24,12,8] weight spectrum:", hist);
console.log(`Leech Lattice Kissing Number: ${leech} (+ 324 = ${leech + 324} Moonshine)`);
for (let n = 1; n <= 12; n++) {
  const diff = (tau[n] - sigmaPowBig(11, n)) % 691n;
  console.log(`  n=${String(n).padStart(2)}: tau(n)=${String(tau[n]).padStart(9)}  (tau - sigma_11) mod 691 = ${diff}`);
}
