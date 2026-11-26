# ADR-0002: Independent Six-Kernel Verification via Palomar Comparator

- **Date:** 2026-11-26
- **Status:** Accepted

## Context
Relying exclusively on Lean's primary elaborator/kernel leaves a single-implementation trusted computing base.

## Decision
Export pure-statement contracts in `lean/Challenge.lean` and `lean/PalomarChallenge.lean` (excluded from `defaultTargets`), discharge all 8 top-level targets with zero `sorry` and zero `native_decide` in `lean/PalomarSolution.lean`, and validate them via `lake comparator --config comparator.json --paranoid`. In CI run 45845614936 the comparator ran six kernels (Lean paranoid, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, Lean default) on the 8 targets and their dependency closure (3,636 declarations). `leanchecker --fresh` and `leanchecker-paranoid --fresh` run separately in the build step.

## Consequences
- Removes single-kernel trust for the 8 comparator targets and their dependency closure, and guards against statement drift between challenge specs and proofs. Declarations outside that closure (for example `fib_mac_lane_pentagon_exact`, `markov_hurwitz_lagrange_barrier`) are checked by Lean and `leanchecker` only.
- The comparator pins no definitions (`definition_names: []`), so it cannot detect a definition that does not mean what its name says; see `ERRATA.md` (2026-11-26 statement audit).
- Forces pure kernel proofs without `native_decide` or compiler trust axioms (`Lean.ofReduceBool`).
