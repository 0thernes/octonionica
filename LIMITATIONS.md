# Limitations and Epistemic Scope (`LIMITATIONS.md`)

**OCTONIONICA v1.0.0** enforces strict honesty about what is formally proved, what is computationally checked on bounded ranges, and what remains open.

## Open Conjectures Explicitly NOT Solved
This repository closes **0 of 1,900** global open conjectures in the Unsolved Problems Mega-Atlas (`docs/MEGA_ATLAS_CROSSCHECK.md`):
1. **Exotic Complex Structures on $S^6$ (`XGEOM-031`):** Theorem `s6_nijenhuis_universal_norm_obstruction` proves that the *canonical $G_2$-invariant octonionic almost-complex structure* $J_p(v) = p \times_7 v$ on $S^6$ is nowhere integrable. Whether $S^6$ admits any *exotic* (non-octonionic) integrable complex structure remains an open problem in differential geometry.
2. **Lehmer's Non-Vanishing Conjecture (`NT-028`):** We prove $\tau(n) \neq 0$ for $1 \le n \le 20$ in the Lean kernel, $1 \le n \le 60$ in exact Python, and $1 \le n \le 120$ in safe Rust. Global non-vanishing $\tau(n) \neq 0$ for all $n \ge 1$ remains open.
3. **Global Markov Uniqueness Conjecture (`NT-083`):** We prove the exact quadratic-residue divisor obstruction $z \mid (x_1 y_2 - x_2 y_1)(x_1 y_2 + x_2 y_1)$ universally in Lean and exhaustively verify uniqueness across all 231 Markov triples with $z \le 10^{15}$ in safe Rust. Frobenius's global uniqueness conjecture for all $m \in \mathbb{N}$ remains open.
4. **Octonionic Particle-Physics Unification (`QM-020`):** Formalizing $\OO(\ZZ)$, $\SSed(\ZZ)$, and $J_3(\OO)$ establishes exact algebraic identities and obstructions only; physical Standard Model unification remains an active research program.

## Technical Scope Boundaries
- **Integer / Cleared-Denominator Models:** Pillars I–III and VI are formalized over exact integers `Int` / `Nat` to avoid external real-analysis dependencies (zero Mathlib). Lifting cleared-denominator polynomial identities to smooth real manifolds ($S^6$ via Newlander–Nirenberg) or unitary $SU(2)$ topological density (Fibonacci anyons via Freedman–Larsen–Wang) relies on standard published theorems cited in `paper/refs.bib`.
- **Single-Pass Finite Kernel Reductions:** `golay_exact_weight_enumerator` checks all $2^{12} = 4{,}096$ codewords in the kernel; `ramanujan_tau_exact_mod691_and_lehmer` checks $1 \le n \le 20$ in the kernel (extended to $120$ in Rust).
- **Pre-Registered Empirical Evaluation:** The 20-seed statistical evaluation (`results/stats_eval.json`) quantifies empirical separation on finite random samples and serves as reproducible quantitative illustration alongside the exact algebraic theorems.
