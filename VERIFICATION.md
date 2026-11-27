# Verification Audit Ledger (`VERIFICATION.md`)

This ledger records every independent verification layer executed on **OCTONIONICA v1.1.0**. All mathematical statements formalized in Lean are classical results over the integers; see `CLAIMS.md`, `LIMITATIONS.md`, and `ERRATA.md` for exact scope and the 2026-11-26 statement audit.

| Layer | Scope | Expected Gate | Status |
|---|---|---|---|
| Lean 4.35.0 `lake build` + `leanchecker --fresh` | All 14 Lean files (`OctonionicaProofs`, `Challenge`, `Solution`, `PalomarSolution`) | 18/18 jobs, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide` | PASS |
| Exhaustive Axiom Audit (`VerifyAxioms.lean`) | 108 explicit `#print axioms` + 662-declaration `Lean.collectAxioms` sweep over `Octonionica.*` | Strictly within `[propext, Classical.choice, Quot.sound]`; `0` forbidden axioms | PASS |
| Six Independent Proof Kernels (8 Targets) | `lake comparator --config comparator.json --paranoid` inside `bubblewrap` covering `T1`–`T7` + master closure (incl. `s6` positivity, `2E8` basis+240-shell, `3x3` `fibF` pentagon, full positive `mod 4` Markov, 3 perturbed-definition tests) | `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, `Lean default` (declarations outside closure checked by Lean + `leanchecker`) | PASS |
| Live Negative Kernel Suite (`scripts/test_negative_kernel.py`) | 3 ephemeral tamper attacks: false octonion associativity, `sorry`, `native_decide` | 3/3 attacks rejected or exposed (`exit != 0`, `sorryAx`, `_native`) | PASS |
| Safe Rust Oracle (`native/`) | `#![forbid(unsafe_code)]`, `cargo clippy --all-targets -- -D warnings`, `cargo test --release`, `audit`, `fuzz 512` | 7/7 tests, 512/512 fuzz, Markov 231/231 unique $\le 10^{15}$, $\tau(1..120)$ + Deligne $p\le 113$ | PASS |
| Node.js Verification (`REQUIRE_RUST_ORACLE=1 npm run verify:all`) | `test/verify.mjs` (11 + mandatory Rust parity), `test/properties.mjs` (2,400), `test/mutants.mjs` (8/8 = 100%), `test/golden.mjs`, `test/server.mjs` (7/7) | 100% pass across all 5 test suites | PASS |
| Executable Examples (`npm run examples`) | `examples/01..03*.mjs` | All 3 examples exit 0 with exact outputs | PASS |
| Exact Python Falsifier (`scripts/verify_exact.py`) | Independent Python `int` oracle across 6 pillars + nested-comment-safe Lean AST scan (incl. `partial` & `PalomarChallenge.lean`) + SHA-256 check | 0 forbidden tokens, 100% checksum match across expanded 68-file manifest | PASS |
| Repo Integrity & Schema (`scripts/check_repo_integrity.py`) | Version parity across 7 files, Draft 2020-12 `repo.yaml` JSON Schema, 0 broken relative links, 100% SPDX, 0 CDNs, 0 placeholders | All integrity checks pass | PASS |
| Pre-Registered Haar Illustrations (`scripts/stats_eval.mjs`) | 20 paired Box–Muller Haar seeds, exact $2^{20}$ sign-flip permutation, Holm–Bonferroni $\alpha=0.01$, + `H0_null` negative control | `H1`–`H4` confirmed ($p_{\mathrm{Holm}} = 3.815 \times 10^{-6}$, `H2` CI brackets $\frac{32}{3}$); `H0_null` not rejected ($p=0.1830$) | PASS |
| Benchmarks (`scripts/bench.mjs`) | 5 anti-hoisted interactive kernels on tagged host hardware (side-effect-free default) | 5/5 median latencies strictly inside budget | PASS |
| Live Crossref Citations (`scripts/check_citations.py`) | All 34 entries in `paper/refs.bib` (29 DOI-bearing + 5 historical/URL entries; year + title/container + retraction enforced) | 29/29 live DOIs verified (`golay1949`, `serre1973` Ch. 7 fixed), 0 retracted, 0 failures | PASS |
| Preprint & arXiv Clean-Room (`scripts/package_dist.py`) | Tectonic compile + standalone temp-dir arXiv tarball rebuild (with `main.bbl`) + page-by-page visual inspection | 0 warnings, 0 overfull/underfull hboxes | PASS |
| Dual Cryptographic Timestamps (`scripts/stamp_timestamps.py`) | DigiCert RFC 3161 `.tsr` (OpenSSL ASN.1 `Status: Granted.` + digest + X.509) + 3-calendar Bitcoin `.ots` binding `CHECKSUMS.sha256` | OpenSSL X.509 `Verification: OK` + 3 OTS calendars | PASS |
| Build Standard v1.2.0 (`scripts/audit-repo.sh`) | All 80 applicable Build Standard checks | 100.0% (80/80, 33/33 core, 0 fail, 0 warnings) | PASS |
