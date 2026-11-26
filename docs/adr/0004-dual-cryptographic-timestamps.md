# ADR-0004: Canonical LF Checksums Bound by Dual RFC 3161 + OpenTimestamps Proofs

- **Date:** 2026-11-26
- **Status:** Accepted

## Context
Windows CRLF checkouts break Linux `sha256sum -c` verification, and repository git commit dates alone are not cryptographically anchored to external trust roots.

## Decision
Normalize all tracked text files to canonical LF (`\n`) before hashing (`scripts/make_manifest.py`), enforce LF in `.gitattributes`, and cryptographically bind `CHECKSUMS.sha256` to BOTH a DigiCert RFC 3161 X.509 timestamp token (`CHECKSUMS.sha256.tsr`) AND a 3-calendar Bitcoin OpenTimestamps proof (`CHECKSUMS.sha256.ots`), verified automatically on every CI run.

## Consequences
- Cross-platform byte-for-byte checksum parity across Windows, macOS, and Ubuntu Linux.
- Dual independent cryptographic priority evidence (PKI TSA + decentralized Bitcoin calendar commitment).
