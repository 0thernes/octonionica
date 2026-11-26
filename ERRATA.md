# Errata (`ERRATA.md`)

No post-release errata have been filed for **OCTONIONICA v1.0.0** (released `2026-11-26`).

During pre-release formal verification and cross-language hardening (see `docs/reviews/2026-11-26-hardening-cycles.md`), three mathematical sign/boundary defects were caught and corrected before tagging `v1.0.0`:
1. Corrected the octonion associator sign on our cyclic Fano orientation from `+2 e_6` to `-2 e_6` (`[e_1, e_2, e_3] = -2 e_6`), caught by the safe Rust differential test suite.
2. Corrected the Malcev–Jacobi associator defect sign from `+3` to `-3` (`2 J(u,v,w) = -3 Im([u,v,w]_O)`), caught by exact Python prototyping.
3. Strengthened the Markov `mod 4` theorem to require explicit positivity (`0 < x ∧ 0 < y ∧ 0 < z`) after the Lean 4.35.0 kernel exposed signed solutions such as `(-1, -1, 1)` with `-1 % 4 = 3`, upgrading the theorem to the full positive classification `(x,y,z) mod 4 ∈ {(1,1,1),(2,1,1),(1,2,1),(1,1,2)}`.
