# ADR-0002: Independent Six-Kernel Verification via Palomar Comparator & Full-Project `lake check`

- **Date:** 2026-11-26 (updated 2026-11-27 for `v1.2.0`)
- **Status:** Accepted

## Context
Relying exclusively on Lean's primary elaborator/kernel leaves a single-implementation trusted computing base.

## Decision
Export pure-statement contracts in `lean/Challenge.lean` and `lean/PalomarChallenge.lean` (excluded from `defaultTargets`), discharge all 8 top-level targets with zero `sorry` and zero `native_decide` in `lean/PalomarSolution.lean`, and validate both the comparator contract (`lake comparator --config comparator.json --paranoid`) and the entire default-target project (`lake check --paranoid`) inside `bubblewrap` on Ubuntu CI. Six independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`) independently type-check every target and default-target declaration (expanded in `v1.2.0` to include full rank-14 $\mathfrak{g}_2 = \operatorname{Der}(\mathbb{O})$ & $\varphi$-invariance in `T2`, universal 27D Albert Jordan identity & Peirce primitivity in `T3`, and true $2E_8$ $\mathbb{Z}$-basis spanning, Ramanujan Euler-product equality, and the 24D Conway Leech lattice $\sqrt{8}\,\Lambda_{24}$ closure/evenness/rootlessness/3-shape minimal shell in `T4`). `leanchecker --fresh` and `leanchecker-paranoid --fresh` run separately in the build step, complemented by a 4-attack live negative kernel tamper-rejection suite (`scripts/test_negative_kernel.py`: false claim, `sorryAx`, `native_decide`, and custom axiom).

## Consequences
- Removes single-kernel trust across both the 8 Palomar comparator targets and every default-target declaration in `OctonionicaProofs`, `Challenge`, `Solution`, and `PalomarSolution`.
- The comparator pins no definitions (`definition_names: []`), so semantic fidelity of `Spec.lean` is audited separately via `docs/statement-fidelity.md`, `ERRATA.md`, and the three zero-axiom perturbed-definition refutations in `lean/OctonionicaProofs/AdversarialTests.lean`.
- Forces pure kernel proofs without `native_decide` or compiler trust axioms (`Lean.ofReduceBool`).
