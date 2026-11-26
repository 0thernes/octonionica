# Verification Audit Ledger (`VERIFICATION.md`)

This ledger records every independent verification layer executed on **OCTONIONICA v1.0.0**.

| Layer | Scope | Expected Gate | Status |
|---|---|---|---|
| Lean 4.35.0 `lake build` | All 14 Lean files (`OctonionicaProofs`, `Challenge`, `Solution`, `PalomarSolution`) | 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide` | PASS |
| Lean Axiom Audit (`VerifyAxioms.lean`) | Every theorem across Pillars I–VI, NonVacuity (7), AdversarialTests (7), Palomar (8) | Strictly within `[propext, Classical.choice, Quot.sound]` | PASS |
| External Proof Checkers | `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin` (+ `lean4lean` in Linux CI via `lake comparator --paranoid`) | Zero disagreements across all independent kernels | PASS |
| Safe Rust Oracle (`native/`) | `#![forbid(unsafe_code)]`, `cargo clippy --all-targets -- -D warnings`, `cargo test --release`, `audit`, `fuzz 512` | 7/7 tests, 512/512 fuzz, Markov 231/231 unique $\le 10^{15}$, $\tau(1..120)$ | PASS |
| Node.js Verification (`npm run verify:all`) | `test/verify.mjs` (11), `test/properties.mjs` (2,400), `test/mutants.mjs` (8/8 = 100%), `test/golden.mjs`, `test/server.mjs` (7/7) | 100% pass across all 5 test suites | PASS |
| Executable Examples (`npm run examples`) | `examples/01..03*.mjs` | All 3 examples exit 0 with exact outputs | PASS |
| Exact Python Falsifier (`scripts/verify_exact.py`) | Independent Python `int` oracle across 6 pillars + nested-comment-safe Lean AST token scan + SHA-256 check | 0 forbidden tokens, 100% checksum match | PASS |
| Pre-Registered Statistics (`scripts/stats_eval.mjs`) | 20 paired seeds, exact $2^{20}$ sign-flip permutation, Holm–Bonferroni $\alpha=0.01$ | `H1`–`H4` all confirmed ($p_{\mathrm{Holm}} = 3.815 \times 10^{-6}$, Cliff's $\delta = 1.000$) | PASS |
| Benchmarks (`scripts/bench.mjs`) | 5 interactive kernels on tagged host hardware | 5/5 median latencies strictly inside budget | PASS |
| Live Crossref Citations (`scripts/check_citations.py`) | All 29 DOIs in `paper/refs.bib` | 29/29 HTTP 200, 0 retracted, 0 failures | PASS |
| Preprint & arXiv Clean-Room (`scripts/package_dist.py`) | Tectonic compile + standalone temp-dir arXiv tarball rebuild + page-by-page visual inspection | 0 warnings, 0 overfull/underfull hboxes, 13 crisp pages | PASS |
| Dual Cryptographic Timestamps (`scripts/stamp_timestamps.py`) | DigiCert RFC 3161 `.tsr` + 3-calendar Bitcoin OpenTimestamps `.ots` binding `CHECKSUMS.sha256` | Verified cryptographically against canonical LF SHA-256 digest | PASS |
| Build Standard v1.2.0 (`scripts/Audit-Repo.ps1`) | All applicable Build Standard checks | 100.0% pass, 0 failures | PASS |
