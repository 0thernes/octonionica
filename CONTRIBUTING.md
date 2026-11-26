# Contributing (`CONTRIBUTING.md`)

Contributions, independent proof audits, external kernel replications, and counterexample checks are welcome.

## Workflow & Quality Bar
1. Keep Lean 4 proofs strictly zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`axiom`, and zero-`native_decide`, pinned to `lean/lean-toolchain` (`leanprover/lean4:v4.35.0`).
2. Keep Rust code `#![forbid(unsafe_code)]`, `#![deny(warnings)]`, and zero external dependencies.
3. Keep Node.js and Python scripts zero-dependency (standard libraries only).
4. Run the full verification suite before committing:
   - `cd lean && lake build && lake env lean VerifyAxioms.lean`
   - `cd native && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- fuzz 512`
   - `npm run verify:all && npm run examples`
   - `python3 scripts/verify_exact.py`
5. Preserve canonical LF line endings on tracked text files and regenerate `CHECKSUMS.sha256` via `python3 scripts/make_manifest.py` whenever tracked artifacts change.
6. All contributions are licensed under Apache-2.0 (code/proofs) and CC-BY-4.0 (documentation/paper).
