# OCTONIONICA Agent & Maintainer Guide (`AGENTS.md`)

This repository implements **OCTONIONICA v1.0.0**, a zero-Mathlib Lean 4.35.0 formalization and multi-language differential verification suite across six exceptional mathematical pillars.

## Author & Attribution Standard
- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
- **ORCID:** `0009-0006-8168-9648`
- **Email / GitHub:** `0_0@0thernes.art` · `https://github.com/0thernes/octonionica`
- **Licenses:** Apache-2.0 (code, proofs, scripts) · CC-BY-4.0 (paper, docs, data, figures)

## Workflow Rules (Build Standard v1.2.0 R1–R8)
- Commit and push directly to `main` with a clean linear history.
- Use plain unsigned commits and plain unsigned `v*` tags (never enable GPG signing, git hooks, branch protection, or PR templates).
- Keep CI strictly informational and non-gating.
- Always use LF line endings on tracked text files before regenerating `CHECKSUMS.sha256` / `MANIFEST.sha256`.

## Verification Commands
```bash
# Lean 4.35.0 proofs + axiom audit + 6-kernel comparator
cd lean && lake build && lake env lean VerifyAxioms.lean
cd lean && lake comparator --config comparator.json --paranoid

# Safe Rust differential oracle & 512-trial fuzzer
cd native && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512

# Node.js unit, 2,400 property, 8/8 mutation, golden, server, examples, stats, benchmarks, pages
npm run verify:all && npm run examples && npm run stats && npm run bench && npm run build:pages

# Exact Python falsifier, checksums, dual cryptographic timestamps, and PDF clean-room rebuild
python3 scripts/verify_exact.py --check-checksums
python3 scripts/stamp_timestamps.py --verify
python3 scripts/check_readme_axioms.py
python3 scripts/package_dist.py
```

## Epistemic Integrity Guardrails
- Never introduce `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `implemented_by` outside the statement-only `lean/PalomarChallenge.lean` contract.
- Every formal claim in `README.md`, `CLAIMS.md`, and `paper/main.tex` must match `lean/OctonionicaProofs/Spec.lean` verbatim.
- Explicitly state that global open conjectures (exotic complex structures on $S^6$, global Lehmer non-vanishing, global Markov Uniqueness) remain open (`0/1,900` Mega-Atlas problems closed).
