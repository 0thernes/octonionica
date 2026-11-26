// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA Golden Snapshot Regression Test

import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  octBasis,
  octAssoc,
  sedMul,
  sedNormSq,
  SED_ZERO_DIV_U,
  SED_ZERO_DIV_V,
  v7Of,
  v7NormSq,
  s6Nijenhuis,
  albertDet,
  albertTrace,
  albertQuadFormS,
  enumerateTwoE8Roots,
  golayWeightHistogram,
  ramanujanTauTable,
  fibonacciAnyonMatrices,
  mat2Tr,
  generateMarkovTree,
} from "../src/engine/octonionica-core.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const SNAP_PATH = path.join(__dirname, "golden", "invariants.snapshot.json");

function computeSnapshot() {
  const X = { a1: 1n, a2: -2n, a3: 3n, u1: octBasis(1), u2: octBasis(2), u3: octBasis(3) };
  const tau = ramanujanTauTable(12);
  const { W } = fibonacciAnyonMatrices();
  const m = generateMarkovTree(50000n);
  return {
    schema: "octonionica-golden-v1",
    oct_assoc_e1_e2_e3: octAssoc(octBasis(1), octBasis(2), octBasis(3)).map(String),
    sed_zero_div_prod_norm: String(sedNormSq(sedMul(SED_ZERO_DIV_U, SED_ZERO_DIV_V))),
    s6_unit_nijenhuis_norm_sq: String(v7NormSq(s6Nijenhuis(v7Of([1, 0, 0, 0, 0, 0, 0]), v7Of([0, 1, 0, 0, 0, 0, 0]), v7Of([0, 0, 1, 0, 0, 0, 0])))),
    albert_sample_invariants: {
      trace: String(albertTrace(X)),
      quad_form_s: String(albertQuadFormS(X)),
      det: String(albertDet(X)),
    },
    e8_root_count: enumerateTwoE8Roots().length,
    golay_weight_enumerator: golayWeightHistogram(),
    ramanujan_tau_1_to_12: tau.slice(1).map(String),
    fib_wordW_trace_cyc10: mat2Tr(W).map(String),
    markov_count_le_50000: m.triples.length,
    markov_unique_le_50000: m.uniqueAll,
  };
}

const current = computeSnapshot();
if (process.argv.includes("--update") || !fs.existsSync(SNAP_PATH)) {
  fs.mkdirSync(path.dirname(SNAP_PATH), { recursive: true });
  fs.writeFileSync(SNAP_PATH, JSON.stringify(current, null, 2) + "\n", "utf8");
  console.log(`Updated golden snapshot: ${SNAP_PATH}`);
} else {
  const expected = JSON.parse(fs.readFileSync(SNAP_PATH, "utf8"));
  assert.deepEqual(current, expected);
  console.log("GOLDEN SNAPSHOT PASSED (exact byte-level invariant match across all 6 pillars).");
}
