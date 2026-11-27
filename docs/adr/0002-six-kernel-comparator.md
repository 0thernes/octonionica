# ADR-0002: Independent Six-Kernel Verification via Palomar Comparator & Full-Project `lake check`

- **Date:** 2026-11-26 (updated 2026-11-27 for `v1.3.0`)
- **Status:** Accepted

## Context
Relying exclusively on Lean's primary elaborator/kernel leaves a single-implementation trusted computing base.

## Decision
Export pure-statement contracts in `lean/Challenge.lean` and `lean/PalomarChallenge.lean` (excluded from `defaultTargets`), discharge all 8 top-level targets with zero `sorry` and zero `native_decide` in `lean/PalomarSolution.lean`, and validate both the comparator contract (`lake comparator --config comparator.json --paranoid`) and the entire default-target project (`lake check --paranoid`) inside `bubblewrap` on Ubuntu CI. Six independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`) independently type-check every target and default-target declaration (expanded through `v1.3.0` to include the 4D sedenion annihilator bijection in `T1`, Harvey–Lawson algebraic $G_2$ calibration + full compact rank-14 $\mathfrak{g}_2 = \operatorname{Der}(\mathbb{O})$ with Jacobi/Cartan/negative-definite trace/$\varphi$-invariance in `T2`, universal 27D Albert Jordan identity & Peirce primitivity in `T3`, true $2E_8$ $\mathbb{Z}$-basis spanning, Ramanujan Euler/Hecke/Deligne, and Conway's 24D Leech lattice $\sqrt{8}\Lambda_{24}$ with constructive `Fin 196560 ≃ LeechMinVec` bijection in `T4`, exact $U(2)$-unitary Fibonacci braiding in `T5`, full Markov tree reachability/coprimality/singular/binary form + Hurwitz $\sqrt{5}$ barrier in `T6`, and 4 perturbed-definition refutations in `T7`). `leanchecker --fresh` and `leanchecker-paranoid --fresh` run separately in the build step, complemented by a 4-attack live negative kernel tamper-rejection suite (`scripts/test_negative_kernel.py`: false claim, `sorryAx`, `native_decide`, and custom axiom).

## Consequences
- Removes single-kernel trust across both the 8 Palomar comparator targets and every default-target declaration in `OctonionicaProofs`, `Challenge`, `Solution`, and `PalomarSolution`.
- Setting `definition_names: []` in `lean/comparator.json` is the **strictest** comparator setting: it allows zero solver-modifiable definition holes, forcing every definition in `Spec.lean` to match identically between `PalomarChallenge.lean` and `PalomarSolution.lean`. Separately, semantic fidelity of `Spec.lean` against textbook definitions is audited via `docs/statement-fidelity.md`, `ERRATA.md`, and the four perturbed-definition refutations in `lean/OctonionicaProofs/AdversarialTests.lean`.
- Forces pure kernel proofs without `native_decide` or compiler trust axioms (`Lean.ofReduceBool`).
