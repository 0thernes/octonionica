# ADR-0003: Zero-Dependency Tri-Language Differential Oracles

- **Date:** 2026-11-26
- **Status:** Accepted

## Context
A formal specification can still encode a sign or orientation bug if definitions are only checked internally within one language.

## Decision
Implement every algebraic structure independently in safe Rust (`native/`, `#![forbid(unsafe_code)]`, zero crates), Node.js ES modules (`src/engine/octonionica-core.js`, `BigInt`, zero npm deps), and Python 3.13 stdlib (`scripts/verify_exact.py`), plus deterministic fuzzing (512 trials in Rust, 2,400 property trials in Node) and 8/8 mutation testing.

## Consequences
- Caught and corrected concrete sign defects before release (e.g., `[e1,e2,e3] = -2 e6` and Malcev–Jacobi `-3`).
- Zero third-party runtime supply-chain risk (`osv-scanner` clean).
