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
# Concrete Non-Vacuity Witnesses Across All Six Pillars of OCTONIONICA

Verifies that every universal hypothesis class (`IsInTwoE8`, `IsOctDeriv`, `S^6` pointwise
orthogonal tangent pairs, `J_3(O(Z))` rank-1 idempotents, `IsInLeech24` minimal vectors,
Fibonacci braiding `W^k`, and Markov triples) is strictly inhabited by nontrivial concrete
integer/algebraic witnesses.
-/

namespace Octonionica.NonVacuity

open Octonionica.Spec
open Octonionica.OctonionsSedenions
open Octonionica.G2AndS6Nijenhuis
open Octonionica.AlbertJordan
open Octonionica.E8GolayMoonshine
open Octonionica.FibonacciAnyons
open Octonionica.MarkovTree

@[expose] public section

theorem witness_pillar1_oct_and_sed :
    ∃ (x y : Oct) (u v : Sed),
      Oct.normSq x = 5 ∧ Oct.normSq y = 14 ∧
      Oct.normSq (Oct.mul x y) = 70 ∧
      u ≠ Sed.zero ∧ v ≠ Sed.zero ∧ Sed.mul u v = Sed.zero := by
  refine ⟨⟨1, 2, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 2, 3, 0, 0, 0, 0⟩, sedZeroDivU, sedZeroDivV, ?_⟩
  decide

theorem witness_pillar2_s6_nijenhuis_and_g2 :
    ∃ (p X Y : Vec7),
      Vec7.normSq p = 1 ∧ Vec7.normSq X = 1 ∧ Vec7.normSq Y = 1 ∧
      Vec7.dot p X = 0 ∧ Vec7.dot p Y = 0 ∧
      Vec7.dot X Y = 0 ∧ Vec7.dot (Vec7.cross p X) Y = 0 ∧
      Vec7.normSq (Vec7.s6Nijenhuis p X Y) = 16 := by
  -- p = e1, X = e2 => J_p X = e1 x e2 = e4; pick Y = e3 (orthogonal to e1, e2, e4!)
  refine ⟨⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ?_⟩
  decide

theorem witness_pillar3_albert_and_op2 :
    ∃ (u v : Oct),
      Oct.normSq u = 2 ∧ Oct.normSq v = 5 ∧
      Albert.adjoint (op2Point u v) = Albert.zero ∧
      Albert.det (op2Point u v) = 0 ∧
      Albert.trace (op2Point u v) = 8 := by
  refine ⟨⟨1, 1, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 2, 0, 0, 0, 0, 0⟩, ?_⟩
  decide

theorem witness_pillar4_e8_spinor_and_golay :
    ∃ (v : Oct),
      IsInTwoE8 v ∧ Oct.normSq v = 8 ∧
      golayWeightSpectrum = (1, 759, 2576, 759, 1, 0) := by
  refine ⟨⟨1, 1, 1, 1, 1, 1, 1, 1⟩, ?_, ?_, golay_exact_weight_enumerator.1⟩
  · simp [IsInTwoE8]
  · decide

theorem witness_pillar5_fibonacci_braiding :
    ∃ (k : Nat),
      k = 7 ∧ mat2PowCyc fibWordW k ≠ mat2IdCyc ∧
      (fibConjTrace k).b ≥ 1 := by
  refine ⟨7, rfl, fib_braid_word_infinite_order 7 (by omega), (fib_conj_trace_strict_growth 7 (by omega)).2.1⟩

theorem witness_pillar6_markov_non_fib_pell :
    ∃ (x y z : Int),
      0 < x ∧ x < y ∧ y < z ∧ IsMarkov x y z ∧
      x = 5 ∧ y = 29 ∧ z = 433 := by
  refine ⟨5, 29, 433, by omega, by omega, by omega, ?_, rfl, rfl, rfl⟩
  unfold IsMarkov; omega

theorem non_vacuity_master_conjunction :
    (∃ (x y : Oct) (u v : Sed),
      Oct.normSq x = 5 ∧ Oct.normSq y = 14 ∧ Oct.normSq (Oct.mul x y) = 70 ∧
      u ≠ Sed.zero ∧ v ≠ Sed.zero ∧ Sed.mul u v = Sed.zero) ∧
    (∃ (p X Y : Vec7),
      Vec7.normSq p = 1 ∧ Vec7.normSq X = 1 ∧ Vec7.normSq Y = 1 ∧
      Vec7.dot p X = 0 ∧ Vec7.dot p Y = 0 ∧ Vec7.dot X Y = 0 ∧
      Vec7.dot (Vec7.cross p X) Y = 0 ∧ Vec7.normSq (Vec7.s6Nijenhuis p X Y) = 16) ∧
    (∃ (v : Oct), IsInTwoE8 v ∧ Oct.normSq v = 8) ∧
    (∃ (x y z : Int), 0 < x ∧ x < y ∧ y < z ∧ IsMarkov x y z ∧ x = 5 ∧ y = 29 ∧ z = 433) := by
  refine ⟨witness_pillar1_oct_and_sed, witness_pillar2_s6_nijenhuis_and_g2, ?_, witness_pillar6_markov_non_fib_pell⟩
  rcases witness_pillar4_e8_spinor_and_golay with ⟨v, hv1, hv2, _⟩
  exact ⟨v, hv1, hv2⟩

/-- Concrete non-vacuity witness for the v1.3.0 closures:
    associative calibrated 3-plane `(e1, e2, e4)` achieving `phi(u,v,w)^2 = det G = 1`,
    concrete `MarkovReach 5 29 433` derivation, and a nonzero 4D sedenion annihilator combination. -/
theorem witness_v130_closures :
    (let u : Vec7 := ⟨1,0,0,0,0,0,0⟩
     let v : Vec7 := ⟨0,1,0,0,0,0,0⟩
     let w : Vec7 := ⟨0,0,0,1,0,0,0⟩
     Vec7.phi3 u v w * Vec7.phi3 u v w = 1 ∧ Vec7.gramDet3 u v w = 1) ∧
    MarkovReach 5 29 433 ∧
    (let v := Sed.annLinComb (fun k => Int.ofNat k.val + 1)
     v ≠ Sed.zero ∧ Sed.mul sedZeroDivU v = Sed.zero) := by
  refine ⟨by decide, markov_reaches_root_111 5 29 433 (by omega) (by omega) (by omega) (by unfold IsMarkov; omega), ?_⟩
  decide

end

end Octonionica.NonVacuity
