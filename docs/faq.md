# Frequently Asked Questions (`docs/faq.md`)

**Q1: Does OCTONIONICA solve the existence of an exotic complex structure on $S^6$, Lehmer's conjecture, or the Markov Uniqueness Conjecture?**
No. OCTONIONICA formalizes classical identities over the integers and runs bounded checks: an integer norm identity for a cleared-denominator Nijenhuis expression of the octonionic almost complex structure on $S^6$ (whose non-integrability is classical, 1951; the link to the real manifold is not formalized), $\tau(n) \neq 0$ for $1 \le n \le 20$ in Lean and $1 \le n \le 120$ in Rust, and Markov uniqueness for the 231 triples with maximum $\le 10^{15}$ in Rust. These ranges are far below published verification. It closes **0 / 1,900** problems in the Unsolved Problems Mega-Atlas (`LIMITATIONS.md`).

**Q2: Why zero Mathlib in Lean 4.35.0?**
Zero external Lean dependencies keeps the entire mathematical specification human-auditable inside one 515-line file (`lean/OctonionicaProofs/Spec.lean`), guarantees instant offline compilation, and simplifies independent checking of the 8 comparator targets by six proof kernels (`ADR-0001`, `ADR-0002`). Declarations outside the comparator closure are checked by Lean and `leanchecker` only.

**Q3: Why does `lean/PalomarChallenge.lean` contain `sorry`?**
`PalomarChallenge.lean` is the statement-only interface contract required by `lake comparator --config comparator.json --paranoid` (excluded from `defaultTargets` in `lakefile.toml`). Every proof module (`OctonionicaProofs/*`, `Challenge.lean`, `Solution.lean`, `PalomarSolution.lean`, `VerifyAxioms.lean`) contains strictly zero `sorry`, zero `admit`, zero `axiom`, and zero `native_decide`.

**Q4: How do I verify cryptographic integrity and priority timestamps?**
Run `sha256sum -c CHECKSUMS.sha256` and `python3 scripts/stamp_timestamps.py --verify`. Both the DigiCert RFC 3161 `.tsr` token and the 3-calendar Bitcoin OpenTimestamps `.ots` proof cryptographically bind the exact SHA-256 digest of `CHECKSUMS.sha256`.
