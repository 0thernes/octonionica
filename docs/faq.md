# Frequently Asked Questions (`docs/faq.md`)

**Q1: Does OCTONIONICA solve the existence of an exotic complex structure on $S^6$, Lehmer's conjecture, or the Markov Uniqueness Conjecture?**
No. OCTONIONICA proves exact algebraic/geometric obstructions and bounded verifications (e.g., nowhere-integrability of the *canonical* $G_2$-invariant octonionic almost-complex structure on $S^6$, $\tau(n) \neq 0$ for $1 \le n \le 120$, Markov uniqueness for all 231 triples $\le 10^{15}$). It explicitly closes **0 / 1,900** global conjectures in the Unsolved Problems Mega-Atlas (`LIMITATIONS.md`).

**Q2: Why zero Mathlib in Lean 4.35.0?**
Zero external Lean dependencies keeps the entire mathematical specification human-auditable inside one 515-line file (`lean/OctonionicaProofs/Spec.lean`), guarantees instant offline compilation, and simplifies independent checking across all six Lean 4.35.0 proof kernels (`ADR-0001`, `ADR-0002`).

**Q3: Why does `lean/PalomarChallenge.lean` contain `sorry`?**
`PalomarChallenge.lean` is the statement-only interface contract required by `lake comparator --config comparator.json --paranoid` (excluded from `defaultTargets` in `lakefile.toml`). Every proof module (`OctonionicaProofs/*`, `Challenge.lean`, `Solution.lean`, `PalomarSolution.lean`, `VerifyAxioms.lean`) contains strictly zero `sorry`, zero `admit`, zero `axiom`, and zero `native_decide`.

**Q4: How do I verify cryptographic integrity and priority timestamps?**
Run `sha256sum -c CHECKSUMS.sha256` and `python3 scripts/stamp_timestamps.py --verify`. Both the DigiCert RFC 3161 `.tsr` token and the 3-calendar Bitcoin OpenTimestamps `.ots` proof cryptographically bind the exact SHA-256 digest of `CHECKSUMS.sha256`.
