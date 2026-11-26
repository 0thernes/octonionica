# ADR-0002: Independent Six-Kernel Verification via Palomar Comparator

- **Date:** 2026-11-26
- **Status:** Accepted

## Context
Relying exclusively on Lean's primary elaborator/kernel leaves a single-implementation trusted computing base.

## Decision
Export pure-statement contracts in `lean/Challenge.lean` and `lean/PalomarChallenge.lean` (excluded from `defaultTargets`), discharge all 8 top-level targets with zero `sorry` and zero `native_decide` in `lean/PalomarSolution.lean`, and validate them via `lake comparator --config comparator.json --paranoid` across `lean`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, and `nanoda_bin`.

## Consequences
- Eliminates single-kernel trust assumptions and guards against accidental statement drift between challenge specs and proofs.
- Forces pure kernel proofs without `native_decide` or compiler trust axioms (`Lean.ofReduceBool`).
