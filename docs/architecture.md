# OCTONIONICA Architecture (`docs/architecture.md`)

**OCTONIONICA v1.0.0** separates pure mathematical specification, zero-Mathlib kernel proofs, independent differential oracles, interactive WebGL2/AudioWorklet visualization, and publication packaging into cleanly isolated layers.

```mermaid
flowchart TD
  SPEC["lean/OctonionicaProofs/Spec.lean (Pure Z / Z[phi] / Z[zeta_10] Definitions)"]
  P1["OctonionsSedenions.lean"]
  P2["G2AndS6Nijenhuis.lean"]
  P3["AlbertJordan.lean"]
  P4["E8GolayMoonshine.lean"]
  P5["FibonacciAnyons.lean"]
  P6["MarkovTree.lean"]
  META["NonVacuity.lean + AdversarialTests.lean"]
  PAL["Challenge.lean + Solution.lean + PalomarSolution.lean + VerifyAxioms.lean"]
  KERNELS["6 Independent Lean 4.35.0 Proof Kernels (lake comparator --paranoid)"]
  RUST["native/ Safe Rust Oracle & 512 Fuzzer"]
  NODE["src/engine/octonionica-core.js + server.mjs + 3D WebGL2 Observatory"]
  PY["scripts/verify_exact.py + stats + figures + Tectonic PDF + Dual Timestamps"]

  SPEC --> P1 & P2 & P3 & P4 & P5 & P6
  P1 --> P3
  P1 & P2 & P3 & P4 & P5 & P6 --> META --> PAL --> KERNELS
  SPEC -. differential parity .-> RUST & NODE & PY
```

## Module Boundaries
- **Pure Specification (`lean/OctonionicaProofs/Spec.lean`):** Contains zero proof obligations beyond `int_sq_nonneg`; defines `Oct`, `Sed`, `Vec7`, `Albert`, `IsInTwoE8`, `e8Cartan`, `golayWeightSpectrum`, `ramanujanTauSeries`, `Golden`, `Cyc10`, `Mat2`, `fibF`, `fibR`, `fibWordW`, `IsMarkov`, `fibNat`, and `pellNat`.
- **Proof Modules (`lean/OctonionicaProofs/*.lean`):** One dedicated module per pillar plus `NonVacuity.lean` and `AdversarialTests.lean`.
- **Safe Rust Oracle (`native/`):** `#![forbid(unsafe_code)]`, zero external crates; extends Ramanujan $\tau(n)$ to $n=120$ (with Deligne primes $\le 113$) and Markov uniqueness BFS to $10^{15}$ (`231` triples), plus 512 SplitMix64 fuzz trials.
- **Node.js Engine & Hardened Server (`src/engine/`, `server.mjs`, `src/web/`):** Zero-dependency ES modules powering both the 5-suite automated test harness and the 6-mode 3D WebGL2 + 48 kHz AudioWorklet Observatory + static Lean 4 Blueprint (`_site/`).
- **Publication & Cryptographic Provenance (`scripts/`, `paper/`, `dist/`):** Pure Python stdlib verification, vector PDF figures, live Crossref citation auditor, Tectonic clean-room packaging, LF SHA-256 manifests, and DigiCert RFC 3161 `.tsr` + 3-calendar Bitcoin OpenTimestamps `.ots`.
