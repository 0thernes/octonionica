# Clean-Room Replication Guide (`REPLICATION.md`)

Every theorem, computational oracle, statistical test, benchmark, vector figure, PDF manuscript, arXiv tarball, SHA-256 checksum, and cryptographic timestamp in **OCTONIONICA v1.1.0** reproduces from scratch with zero third-party npm packages, zero external Python packages (pure stdlib; optional `pyyaml` + `jsonschema` only for full Draft 2020-12 `repo.yaml` validation), and zero Mathlib downloads.

## Prerequisites
- **Lean 4.35.0** via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`)
- **Rust** (`cargo`, `clippy`, stable 1.87+)
- **Node.js** 20+ (22 LTS recommended)
- **Python** 3.11+ (stdlib only for all verification, figure generation, citation checks, and manifests; optional `pyyaml` + `jsonschema` for Draft 2020-12 JSON Schema validation)
- **Tectonic** 0.15+ (for zero-warning AMS-LaTeX PDF compilation)
- **OpenSSL** (for RFC 3161 `.tsr` ASN.1/X.509 verification and re-minting)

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

# 2. Lean 4.35.0 clean rebuild, 108 explicit + 662-decl exhaustive axiom audit, live negative kernel suite, and 6-kernel comparator
cd lean
lake clean && lake build
lake env lean VerifyAxioms.lean > ../results/lean_axioms_repro.txt
diff -u ../results/lean_axioms.txt ../results/lean_axioms_repro.txt
lake env leanchecker --fresh PalomarSolution
lake comparator --config comparator.json --paranoid
cd ..
python3 scripts/test_negative_kernel.py

# 3. Safe Rust differential oracle & 512 deterministic fuzz trials
cd native
cargo clippy --all-targets -- -D warnings
cargo test --release
cargo run --release -- audit
cargo run --release -- fuzz 512
cd ..

# 4. Node.js core tests (mandatory Rust parity), 2,400 properties, 8/8 mutants, golden, server, examples, stats, benchmarks
# Note: `npm run stats` and `npm run bench` are read-only by default (pass `--write` to update results/*.json).
REQUIRE_RUST_ORACLE=1 npm run verify:all
npm run examples
npm run stats
npm run bench
npm run build:pages

# 5. Live Crossref citation audit, pure-Python vector figure regeneration & zero-warning PDF / arXiv rebuild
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
| 2026-11-26 | Author Clean-Room v1.1.0 (`win32-x64`, Lean 4.35.0, Rust 1.94.1, Node 25.8.2, Python 3.13.12, Tectonic 0.17.0) | Full Lean 108 explicit + 662-decl sweep + 3/3 negative kernel suite, Rust 512 fuzz + mandatory Node parity, `verify:all`, `stats-v2` + `H0_null`, Python oracle, Draft 2020-12 schema, 34 bib entries (29/29 year+title DOIs), 16-page PDF + arXiv tarball (`main.bbl`), OpenSSL `.tsr` + 3-calendar `.ots` | PASS |
| 2026-11-26 | GitHub Actions CI (`ubuntu-latest`, `macos-latest`, `windows-latest`) | 6-kernel `lake comparator --paranoid`, live negative kernel suite, Rust Ubuntu/Windows + mandatory Node parity, 3-OS Node/Python + Linux `sha256sum -c`, Tectonic PDF + SLSA attestations | PASS |
