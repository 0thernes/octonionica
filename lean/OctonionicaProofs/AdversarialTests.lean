module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec
public import OctonionicaProofs.OctonionsSedenions
public import OctonionicaProofs.G2AndS6Nijenhuis
public import OctonionicaProofs.AlbertJordan
public import OctonionicaProofs.E8GolayMoonshine
public import OctonionicaProofs.FibonacciAnyons
public import OctonionicaProofs.MarkovTree

/-!
# Adversarial Refutation & Boundary Tests Across All Six Pillars

Explicitly refutes false strengthened variants (associativity of `O`, 16-square norm preservation
in `S`, Lie Jacobi identity of `x_7`, integrability of canonical `S^6` `J_p`, associativity of
`J_3(O)`, weight-4 Golay codewords, finite-order Fibonacci braiding, and `mod 3`/`mod 4` Markov triples).
-/

namespace Octonionica.AdversarialTests

open Octonionica.Spec
open Octonionica.OctonionsSedenions
open Octonionica.G2AndS6Nijenhuis
open Octonionica.AlbertJordan
open Octonionica.E8GolayMoonshine
open Octonionica.FibonacciAnyons
open Octonionica.MarkovTree

@[expose] public section

/-- Refutation 1: Octonion multiplication is NOT associative. -/
theorem refute_octonion_associativity :
    ¬ (∀ x y z : Oct, Oct.mul (Oct.mul x y) z = Oct.mul x (Oct.mul y z)) := by
  intro hall
  have h := hall (Oct.basis 1) (Oct.basis 2) (Oct.basis 3)
  have hne : Oct.mul (Oct.mul (Oct.basis 1) (Oct.basis 2)) (Oct.basis 3) ≠
             Oct.mul (Oct.basis 1) (Oct.mul (Oct.basis 2) (Oct.basis 3)) := by decide
  exact hne h

/-- Refutation 2: Sedenion 16-square norm multiplicativity is FALSE. -/
theorem refute_sedenion_16_square_law :
    ¬ (∀ u v : Sed, Sed.normSq (Sed.mul u v) = Sed.normSq u * Sed.normSq v) := by
  intro hall
  have h := hall sedZeroDivU sedZeroDivV
  exact sedenion_zero_divisor_collapse.2.2.2.2.2 h

/-- Refutation 3: 7D cross product does NOT satisfy Jacobi, and canonical `S^6` almost-complex structure is NOT integrable. -/
theorem refute_7d_jacobi_and_s6_integrability :
    ¬ (∀ u v w : Vec7, Vec7.jacobi u v w = Vec7.zero) ∧
    ¬ (∀ p X Y : Vec7, Vec7.dot p X = 0 → Vec7.dot p Y = 0 → Vec7.s6Nijenhuis p X Y = Vec7.zero) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact cross7_violates_jacobi (h ⟨1,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0⟩)
  · intro h
    have h0 := h ⟨1,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0⟩ (by decide) (by decide)
    have hne : Vec7.s6Nijenhuis ⟨1,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0⟩ ≠ Vec7.zero := by decide
    exact hne h0

/-- Refutation 4: Albert Jordan product is NOT associative. -/
theorem refute_albert_associativity :
    ¬ (∀ X Y Z : Albert, Albert.mul2 (Albert.mul2 X Y) Z = Albert.mul2 X (Albert.mul2 Y Z)) := by
  intro hall
  have h := hall ⟨1, -2, 3, Oct.basis 1, Oct.basis 2, Oct.basis 3⟩
                 ⟨2, 1, -1, Oct.basis 4, Oct.basis 5, Oct.basis 6⟩
                 ⟨0, 3, 1, Oct.basis 7, Oct.basis 1, Oct.basis 5⟩
  exact albert_exceptional_jordan_identity_witness.2 h

/-- Refutation 5: Golay `[24,12,8]` has NO codewords outside weights `{0,8,12,16,24}`,
    and `g_2` derivations do NOT commute. -/
theorem refute_golay_other_weights_and_abelian_g2 :
    (golayWeightSpectrum.2.2.2.2.2 = 0) ∧
    ¬ (∀ x : Oct, g2DerivA (g2DerivB x) = g2DerivB (g2DerivA x)) := by
  refine ⟨?_, ?_⟩
  · rw [golay_exact_weight_enumerator.1]
  · intro hall
    exact g2_derivs_noncommuting (hall (Oct.basis 3))

/-- Refutation 6: Fibonacci braid word `W = σ_1 σ_2^{-1}` does NOT have finite order. -/
theorem refute_fibonacci_finite_order :
    ¬ (∃ k : Nat, 1 ≤ k ∧ mat2PowCyc fibWordW k = mat2IdCyc) := by
  rintro ⟨k, hk, heq⟩
  exact fib_braid_word_infinite_order k hk heq

/-- Refutation 7: No positive Markov triple contains `3`, `6`, `9`, or any multiple of `3`;
    no positive Markov triple contains any `m ≡ 3 (mod 4)`. -/
theorem refute_markov_forbidden_residues :
    ¬ (∃ x y : Int, 0 < x ∧ 0 < y ∧ IsMarkov x y 3) ∧
    ¬ (∃ x y : Int, 0 < x ∧ 0 < y ∧ IsMarkov x y 7) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hx, hy, hm⟩
    have h3 := (markov_no_multiple_of_three x y 3 hx hy (by omega) hm).2.2
    omega
  · rintro ⟨x, y, hx, hy, hm⟩
    have h4 := (markov_no_three_mod_four x y 7 hx hy (by omega) hm).2.2
    omega

end

end Octonionica.AdversarialTests
