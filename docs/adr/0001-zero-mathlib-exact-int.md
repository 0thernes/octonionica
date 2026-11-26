# ADR-0001: Zero-Mathlib Exact Integer and Cyclotomic Formalization

- **Date:** 2026-11-26
- **Status:** Accepted

## Context
Importing Mathlib introduces tens of thousands of transitive declarations, multi-gigabyte cache downloads, and complex typeclass hierarchies that obscure statement fidelity audits and complicate multi-kernel checking.

## Decision
Formalize all six pillars of OCTONIONICA strictly in pure Lean 4.35.0 (`lean/OctonionicaProofs/Spec.lean`) with zero external dependencies (`lake-manifest.json` empty), clearing denominators over `Int` (`Albert.mul2`, `Vec7.s6NablaJ`, `IsInTwoE8`) and constructing exact rings `Golden` ($\ZZ[\phi]$) and `Cyc10` ($\ZZ[\zeta_{10}]$) directly.

## Consequences
- Every theorem statement is human-auditable directly from `Spec.lean` in minutes.
- Clean-room builds compile in seconds offline with zero Mathlib cache dependency.
- Analytic bridges to smooth real manifolds ($S^6$ Newlander–Nirenberg) and topological $SU(2)$ density are explicitly cited and documented as scope boundaries in `LIMITATIONS.md`.
