// SPDX-License-Identifier: Apache-2.0
import {
  octBasis, octAssoc, sedMul, sedNormSq, SED_ZERO_DIV_U, SED_ZERO_DIV_V,
  v7Of, s6Nijenhuis, v7NormSq, albertOp2Point, albertDet, albertTrace, albertEigenvalues,
} from "../src/engine/octonionica-core.js";

console.log("=== Example 01: Octonions O(Z), Sedenions S(Z), S^6 Nijenhuis & 27D Albert J_3(O) ===");
console.log("Octonion associator [e1, e2, e3]:", octAssoc(octBasis(1), octBasis(2), octBasis(3)).map(String));
const prod = sedMul(SED_ZERO_DIV_U, SED_ZERO_DIV_V);
console.log(`Sedenion collapse: N(u)=${sedNormSq(SED_ZERO_DIV_U)}, N(v)=${sedNormSq(SED_ZERO_DIV_V)}, N(u*v)=${sedNormSq(prod)}`);
const nj = s6Nijenhuis(v7Of([1,0,0,0,0,0,0]), v7Of([0,1,0,0,0,0,0]), v7Of([0,0,1,0,0,0,0]));
console.log(`S^6 canonical Nijenhuis ||N_J(e1; e2, e3)||^2 = ${v7NormSq(nj)} (strictly non-integrable)`);
const P = albertOp2Point([1n,1n,0n,0n,0n,0n,0n,0n], [1n,0n,2n,0n,0n,0n,0n,0n]);
console.log(`OP^2 primitive idempotent: Tr(P)=${albertTrace(P)}, det(P)=${albertDet(P)}, eigs=[${albertEigenvalues(P).map((v) => v.toFixed(3)).join(", ")}]`);
