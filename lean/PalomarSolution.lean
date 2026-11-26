module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import Solution

/-!
# Palomar Comparator Verified Solution (`PalomarSolution.lean`)

Zero-`sorry`, zero-`native_decide`, zero-Mathlib proofs matching `PalomarChallenge.lean`
across all six independent Lean 4.35.0 proof kernels.
-/

namespace Octonionica.Palomar

open Octonionica.Challenge

public theorem t1_octonions_moufang_and_sedenions : T1_OctonionsAndSedenions :=
  Octonionica.Solution.t1_octonions_and_sedenions
public theorem t2_g2_cross_product_and_s6_nijenhuis : T2_G2AndS6Nijenhuis :=
  Octonionica.Solution.t2_g2_and_s6_nijenhuis
public theorem t3_albert_jordan_and_freudenthal_cubic : T3_AlbertJordan27D :=
  Octonionica.Solution.t3_albert_jordan_27d
public theorem t4_e8_golay_leech_and_ramanujan_tau : T4_E8GolayLeechRamanujan :=
  Octonionica.Solution.t4_e8_golay_leech_ramanujan
public theorem t5_fibonacci_anyons_coherence_and_infinite_order : T5_FibonacciAnyonsUniversal :=
  Octonionica.Solution.t5_fibonacci_anyons_universal
public theorem t6_markov_tree_and_uniqueness_obstructions : T6_MarkovCubicTree :=
  Octonionica.Solution.t6_markov_cubic_tree
public theorem t7_non_vacuity_sanity : T7_NonVacuityAndAdversarialRefutations :=
  Octonionica.Solution.t7_non_vacuity_and_adversarial
public theorem prove_all_octonionica_theorems : AllOctonionicaTheorems :=
  Octonionica.Solution.prove_all_octonionica_theorems

end Octonionica.Palomar
