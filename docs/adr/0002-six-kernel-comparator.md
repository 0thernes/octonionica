# ADR-0002: Independent Six-Kernel Verification via Palomar Comparator

- **Date:** 2026-11-26 (updated for `v1.1.0`)
- **Status:** Accepted

## Context
Relying exclusively on Lean's primary elaborator/kernel leaves a single-implementation trusted computing base.

## Decision
Export pure-statement contracts in `lean/Challenge.lean` and `lean/PalomarChallenge.lean` (excluded from `defaultTargets`), discharge all 8 top-level targets with zero `sorry` and zero `native_decide` in `lean/PalomarSolution.lean`, and validate them via `lake comparator --config comparator.json --paranoid`. In Ubuntu CI, the comparator runs six independent kernels (Lean paranoid, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and Lean default) on the 8 targets and their dependency closure (`v1.0.0` baseline: CI run 45845614936, 3,636 declarations; strengthened in `v1.1.0` to include `s6_nijenhuis_nowhere_zero_on_complex_ortho` in `T2`, `two_e8_basis_gram_eq_cartan` & `two_e8_minimal_shell_exact_240` in `T4`, `fib_mac_lane_pentagon_matrix` in `T5`, `markov_positive_mod4_classification` in `T6`, and three perturbed-definition refutations in `T7`). `leanchecker --fresh` and `leanchecker-paranoid --fresh` run separately in the build step, complemented by a 3-attack live negative kernel tamper-rejection suite (`scripts/test_negative_kernel.py`).

## Consequences
- Removes single-kernel trust for the 8 comparator targets and their dependency closure, and guards against statement drift between challenge specs and proofs. Declarations outside that closure (for example `fib_mac_lane_pentagon_exact` and `markov_hurwitz_lagrange_barrier`) are checked by Lean and `leanchecker` only.
- The comparator pins no definitions (`definition_names: []`), so it cannot on its own detect a definition that does not mean what its name says; semantic fidelity is audited via `docs/statement-fidelity.md`, `ERRATA.md`, and the three perturbed-definition refutations in `lean/OctonionicaProofs/AdversarialTests.lean`.
- Forces pure kernel proofs without `native_decide` or compiler trust axioms (`Lean.ofReduceBool`).
