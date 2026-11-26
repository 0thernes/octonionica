# Upgrading Guide (`UPGRADING.md`)

## v1.0.0 (Initial Release — 2026-11-26)
- Initial public release of **OCTONIONICA**. No prior versions require migration.
- When upgrading future `v1.x` releases:
  1. Verify `lean/lean-toolchain` matches the installed `elan` toolchain (`leanprover/lean4:v4.35.0`).
  2. Re-run `just verify` (or `npm run verify:all`, `cargo test --release`, `lake build`, `python3 scripts/verify_exact.py --check-checksums`).
  3. Confirm `sha256sum -c CHECKSUMS.sha256` and `python3 scripts/stamp_timestamps.py --verify` pass cleanly.
