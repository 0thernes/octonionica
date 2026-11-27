# Clean-Room Replication Guide (`REPLICATION.md`)

Every theorem, computational oracle, statistical test, benchmark, vector figure, PDF manuscript, arXiv tarball, SHA-256 checksum, and cryptographic timestamp in **OCTONIONICA v1.3.0** reproduces from scratch with zero third-party npm packages, zero external Python packages (pure stdlib; optional `pyyaml` + `jsonschema` only for full Draft 2020-12 `repo.yaml` validation), and zero Mathlib downloads.

## Prerequisites
- **Lean 4.35.0** via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`)
- **Rust** (`cargo`, `clippy`, stable 1.87+)
- **Node.js** 20+ (22 LTS recommended)
- **Python** 3.11+ (stdlib only for all verification, figure generation, citation checks, and manifests; optional `pyyaml` + `jsonschema` for Draft 2020-12 JSON Schema validation)
- **Tectonic** 0.15+ (for zero-warning AMS-LaTeX PDF compilation)
- **OpenSSL** (for strict RFC 3161 `.tsr` ASN.1/X.509 verification and re-minting)

## End-to-End Clean-Room Reproduction
```bash
git clone https://github.com/0thernes/octonionica.git
cd octonionica

# 1. Verify frozen SHA-256 checksums & dual timestamps FIRST (before any local builds)
python3 scripts/verify_exact.py --check-checksums
python3 scripts/check_readme_axioms.py
python3 scripts/check_repo_integrity.py
python3 scripts/stamp_timestamps.py --verify
sha256sum -c CHECKSUMS.sha256

# 2. Lean 4.35.0 clean rebuild, 147 explicit + 973-decl exhaustive axiom audit, live 4-attack negative kernel suite, and 6-kernel comparator + full-project check
cd lean
lake clean && lake build --wfail
lake env lean VerifyAxioms.lean > ../results/lean_axioms_repro.txt
diff -u ../results/lean_axioms.txt ../results/lean_axioms_repro.txt
lake env leanchecker --fresh PalomarSolution
lake env leanchecker-paranoid --fresh PalomarSolution
lake comparator --config comparator.json --paranoid
lake check --paranoid
cd ..
python3 scripts/test_negative_kernel.py

# 3. Safe Rust differential oracle & 512 deterministic fuzz trials
cd native
cargo clippy --all-targets -- -D warnings
cargo test --release
cargo run --release -- audit
cargo run --release -- fuzz 512
cd ..

# 4. Node.js core tests (mandatory Rust parity), 2,400 properties, 12/12 mutants, golden, 8/8 server security/symlink-jail, examples, stats parity, benchmarks
# Note: `npm run stats` and `npm run bench` are read-only by default (pass `--write` to update results/*.json).
REQUIRE_RUST_ORACLE=1 npm run verify:all
npm run examples
node scripts/stats_eval.mjs --check
npm run bench
npm run build:pages

# 5. Live Crossref+URL citation audit, pure-Python vector figure regeneration & zero-warning PDF / arXiv rebuild
python3 scripts/check_citations.py
python3 scripts/generate_figures.py
python3 scripts/package_dist.py
```

## Running the Live 3D Observatory Locally
```bash
npm start
# Open http://127.0.0.1:4173/ (and http://127.0.0.1:4173/blueprint/ after npm run build:pages)
```

## Independent Replication Log
| Date | Replicator / Environment | Scope Verified | Outcome |
|---|---|---|---|
| 2026-11-27 | Author Clean-Room v1.3.0 (`win32-x64`, Lean 4.35.0, Rust 1.94.1, Node 25.8.2, Python 3.13.12, Tectonic 0.17.0) | Full Lean 147 explicit + 973-decl sweep (`M5`–`M10` incl. constructive `Fin 196560 ≃ LeechMinVec` bijection) + `leanchecker-paranoid` + 4/4 negative kernel suite, Rust 8/8 + 512 fuzz + `i128` Deligne + mandatory Node parity, `verify:all` (12 unit, 2,400 prop, 12/12 mutants, 8/8 server), `stats-v3 --check`, Python oracle, Draft 2020-12 schema, 35 bib entries (30/30 DOIs + 2/2 URLs), zero-warning PDF (exact 8×30 $E_8$ Petrie Fig 3) + arXiv tarball (`main.bbl`), 82-file LF manifest, hard OpenSSL X.509 `.tsr` + 3-calendar `.ots`, 80/80 audit | PASS |
| 2026-11-27 | GitHub Actions CI (`ubuntu-latest`, `macos-latest`, `windows-latest`, `v1.2.0`) | 6-kernel `lake comparator --paranoid` + `lake check --paranoid`, 4/4 live negative kernel suite, Rust Ubuntu/Windows + mandatory Node parity, 3-OS Node/Python + Linux `sha256sum -c`, Tectonic PDF + Pages + Release/SLSA attestations + SWH snapshot | PASS |
| 2026-11-26 | GitHub Actions CI (`ubuntu-latest`, `macos-latest`, `windows-latest`, `v1.1.0`) | 6-kernel `lake comparator --paranoid`, live negative kernel suite, Rust Ubuntu/Windows + mandatory Node parity, 3-OS Node/Python + Linux `sha256sum -c`, Tectonic PDF + SLSA attestations | PASS |
