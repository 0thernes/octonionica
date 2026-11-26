# Security Policy (`SECURITY.md`)

## Supported Versions
| Version | Supported |
|---|---|
| `1.0.x` | Yes |

## Security Architecture
- **Safe Rust (`native/`):** `#![forbid(unsafe_code)]`, `#![deny(warnings)]`, zero external crates.
- **Zero-Dependency Node.js & Python:** Standard library only; zero runtime third-party packages.
- **Hardened Observatory Server (`server.mjs`):** Binds loopback `127.0.0.1` by default, enforces strict `Content-Security-Policy`, `X-Frame-Options: DENY`, `X-Content-Type-Options: nosniff`, `COOP/COEP`, HTTP `GET/HEAD`-only allowlist, null-byte/backslash/path-traversal jail, and graceful `EIO` error containment (verified in `test/server.mjs`).
- **Cryptographic Provenance:** `CHECKSUMS.sha256` bound by DigiCert RFC 3161 (`CHECKSUMS.sha256.tsr`) and multi-calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`), plus GitHub SLSA Build Provenance attestations on releases.

## Reporting a Vulnerability
Please email `0_0@0thernes.art` with reproduction steps and affected file paths. Do not publish exploits publicly before coordination; expect acknowledgement within 72 hours.
