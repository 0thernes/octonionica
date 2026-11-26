# STRIDE Threat Model (`docs/threat-model.md`)

Scope: Local Observatory HTTP Server (`server.mjs`), static GitHub Pages bundle (`_site/`), Lean/Rust/Node/Python verification pipeline, and cryptographic release artifacts.

| STRIDE Category | Threat Scenario | Mitigation Implemented | Verification |
|---|---|---|---|
| **Spoofing** | Forged authorship or backdated priority claim | Author ORCID `0009-0006-8168-9648`, DigiCert RFC 3161 `.tsr`, 3-calendar Bitcoin `.ots`, GitHub SLSA attestations, Software Heritage SWHID | `scripts/stamp_timestamps.py --verify`, `gh attestation verify` |
| **Tampering** | Silent modification of proofs, PDFs, or datasets; CRLF drift breaking Linux hashes | LF-normalized `CHECKSUMS.sha256` & `MANIFEST.sha256`; verbatim README axiom guard; 6-kernel `lake comparator --paranoid` | `sha256sum -c CHECKSUMS.sha256`, `scripts/check_readme_axioms.py` |
| **Repudiation** | Disputed verification provenance or hidden proof axioms (`sorryAx`, `Lean.ofReduceBool`) | Exhaustive `VerifyAxioms.lean` diffed live in CI + nested-comment-safe AST token scan | `ci.yml` (`lean-six-kernels`), `scripts/verify_exact.py` |
| **Information Disclosure** | Path traversal reading arbitrary host files via `server.mjs`; accidental secrets committed | Root jail with `path.resolve` prefix check, null-byte/backslash/`..` denial, loopback `127.0.0.1` bind, `gitleaks` full-history scan | `test/server.mjs` (403/400 checks), `ci.yml` (`standard-and-security`) |
| **Denial of Service** | Unhandled disk `EIO` crashing `server.mjs`; non-GET verb abuse | Async read error handler returning clean HTTP `500` while `/healthz` stays `200`; strict `GET/HEAD`-only method allowlist (`405`) | `test/server.mjs` (`EIO` fault-injection test) |
| **Elevation of Privilege** | Unsafe memory access in Rust, XSS/script injection in WebGL2 Observatory, compromised third-party deps | `#![forbid(unsafe_code)]`, zero third-party deps across Lean/Rust/Node/Python, strict CSP (`default-src 'self'; object-src 'none'`), `X-Frame-Options: DENY` | `cargo clippy -- -D warnings`, `test/server.mjs` |
