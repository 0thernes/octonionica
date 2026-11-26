# Third-Party Notices (`THIRD_PARTY_NOTICES.md`)

**OCTONIONICA v1.0.0** ships with **zero runtime third-party dependencies** across Lean 4 (zero Mathlib), Rust (`Cargo.toml` has zero external crates), Node.js (`package.json` has zero `dependencies`/`devDependencies`), and Python (`pyproject.toml` uses the Python 3.13 standard library only).

## Build & Verification Toolchains (External System Tools)
- **Lean 4.35.0** (`leanprover/lean4`, Apache-2.0) and independent external proof kernels (`leanchecker`, `lean4lean`, `con-leche`, `con-ron`, `nanoda_bin`).
- **Rust / Cargo / Clippy** (Apache-2.0 / MIT).
- **Node.js** (MIT) and **Python 3** (PSF-2.0).
- **Tectonic** (MIT) for zero-warning AMS-LaTeX typesetting.
- **OpenSSL** (Apache-2.0) for RFC 3161 trusted timestamping via DigiCert TSA; public OpenTimestamps v1 HTTP calendars for Bitcoin calendar attestations.
- **Build Standard v1.2.0 Audit Scripts** (`scripts/Audit-Repo.ps1`, `scripts/audit-repo.sh`, `scripts/audit-checks.tsv`, `repo-standard.schema.json`), licensed under Apache-2.0.
