# Clean-Room Replication Guide (`REPLICATION.md`)

Every theorem, computational oracle, statistical test, benchmark, vector figure, PDF manuscript, arXiv tarball, SHA-256 checksum, and cryptographic timestamp in **OCTONIONICA v1.0.0** reproduces from scratch with zero third-party npm or PyPI packages and zero Mathlib downloads.

## Prerequisites
- **Lean 4.35.0** via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`)
- **Rust** (`cargo`, `clippy`, stable 1.87+)
- **Node.js** 20+ (22 LTS recommended)
- **Python** 3.11+ (3.13 stdlib only, zero external packages)
- **Tectonic** 0.15+ (for zero-warning AMS-LaTeX PDF compilation)
- **OpenSSL** (optional, only if re-minting RFC 3161 `.tsr` tokens)

## End-to-End Clean-Room Reproduction
```bash
git clone https://github.com/0thernes/octonionica.git
cd octonionica

# 1. Lean 4.35.0 clean rebuild, axiom audit, and 6-kernel comparator
cd lean
lake clean && lake build
lake env lean VerifyAxioms.lean > ../results/lean_axioms_repro.txt
diff -u ../results/lean_axioms.txt ../results/lean_axioms_repro.txt
lake comparator --config comparator.json --paranoid
cd ..

# 2. Safe Rust differential oracle & 512 deterministic fuzz trials
cd native
cargo clippy --all-targets -- -D warnings
cargo test --release
cargo run --release -- audit
cargo run --release -- fuzz 512
cd ..

# 3. Node.js core tests, 2,400 property trials, 8/8 mutants, golden, server, examples, stats, benchmarks
npm run verify:all
npm run examples
npm run stats
npm run bench
npm run build:pages

# 4. Exact Python falsifier, checksums, verbatim README axiom guard, dual cryptographic timestamps
python3 scripts/verify_exact.py --check-checksums
python3 scripts/check_readme_axioms.py
python3 scripts/stamp_timestamps.py --verify
sha256sum -c CHECKSUMS.sha256

# 5. Live Crossref citation audit, vector figure regeneration & zero-warning PDF / arXiv rebuild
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
| 2026-11-26 | Author Clean-Room (`win32-x64`, Lean 4.35.0, Rust 1.94.1, Node 25.8.2, Python 3.13.12, Tectonic 0.17.0) | Full Lean + 5 local kernels, Rust 512 fuzz, Node `verify:all`, Python oracle, 29 DOIs, PDF + arXiv tarball, dual timestamps | PASS |
| 2026-11-26 | GitHub Actions CI (`ubuntu-latest`, `macos-latest`, `windows-latest`) | 6-kernel `lake comparator --paranoid`, Rust Ubuntu/Windows, 3-OS Node/Python + Linux `sha256sum -c`, Tectonic PDF + SLSA attestations | PASS |
