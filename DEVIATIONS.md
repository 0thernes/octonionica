# Deviations from Build Standard v1.2.0 (`DEVIATIONS.md`)

This repository follows the Build Standard for LLMs **v1.2.0** (90 items, R1–R8) and Defensible Independent AI Research Playbook **v1.3** (43 items).

## Recorded Deviations
- **None (0 deviations).** All R1–R8 workflow constraints (direct-to-`main`, unsigned commits/tags, zero git hooks, zero branch protection, zero PR templates, informational CI) and all applicable Build Standard checks pass cleanly.
- **Note on `lean/PalomarChallenge.lean`:** Excluded from `defaultTargets` in `lean/lakefile.toml`, `PalomarChallenge.lean` contains statement-only `:= by sorry` target declarations required by `lake comparator --config comparator.json --paranoid` to compare theorem types against the zero-`sorry` proofs in `lean/PalomarSolution.lean`. Every proof file in `lean/OctonionicaProofs/`, `Challenge.lean`, `Solution.lean`, `PalomarSolution.lean`, and `VerifyAxioms.lean` has zero `sorry`, zero `admit`, zero `axiom`, and zero `native_decide`.
