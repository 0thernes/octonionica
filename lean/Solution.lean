module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import OctonionicaProofs

/-!
# OCTONIONICA Master Solution (`Solution.lean`)

Discharges all seven top-level specifications in `Challenge.lean` and the master conjunction.
-/

namespace Octonionica.Solution

open Octonionica.Spec
open Octonionica.Challenge
open Octonionica.OctonionsSedenions
open Octonionica.G2AndS6Nijenhuis
open Octonionica.AlbertJordan
open Octonionica.E8GolayMoonshine
open Octonionica.FibonacciAnyons
open Octonionica.MarkovTree
open Octonionica.NonVacuity
open Octonionica.AdversarialTests

@[expose] public section

theorem t1_octonions_and_sedenions : T1_OctonionsAndSedenions := by
  refine ⟨oct_degen_graves_eight_square, oct_left_moufang, oct_right_moufang, oct_middle_moufang,
          oct_strictly_non_associative.2, ?_, sedenion_annihilator_iff_unique_basis4⟩
  refine ⟨sedZeroDivU, sedZeroDivV,
          sedenion_zero_divisor_collapse.1,
          sedenion_zero_divisor_collapse.2.1,
          sedenion_zero_divisor_collapse.2.2.2.2.1,
          sedenion_zero_divisor_collapse.2.2.2.2.2⟩

theorem t2_g2_and_s6_nijenhuis : T2_G2AndS6Nijenhuis :=
  ⟨cross7_lagrange_norm,
   malcev_jacobi_associator_defect,
   g2_derivA_leibniz,
   g2_derivB_leibniz,
   g2_derivs_noncommuting,
   s6_strictly_nearly_kahler,
   s6_nijenhuis_universal_norm_obstruction,
   fun p X Y hpx hpy hxy hj hp hx hy =>
     s6_nijenhuis_nowhere_zero_on_complex_ortho p X Y hp hx hy hpx hpy hxy hj,
   g2_deriv_iff_unique_basis14_comb,
   g2_deriv_bracket_closed,
   g2_deriv_preserves_phi3,
   phi3_harvey_lawson_calibration_identity,
   phi3_comass_one_calibration,
   g2_deriv_bracket_jacobi,
   g2_cartan_rank2_commuting,
   g2_trace_form_negative_definite⟩

theorem t3_albert_jordan_27d : T3_AlbertJordan27D :=
  ⟨albert_mul2_comm,
   albert_freudenthal_adjoint_identity,
   albert_cubic_cayley_hamilton,
   albert_op2_primitive_idempotent,
   albert_universal_jordan_identity,
   albert_op2_peirce_primitivity⟩

theorem t4_e8_golay_leech_ramanujan : T4_E8GolayLeechRamanujan := by
  refine ⟨two_e8_even_norm_mod8,
          two_e8_basis_gram_eq_cartan,
          two_e8_basis_spans_uniquely,
          two_e8_minimal_shell_exact_240,
          golay_exact_weight_enumerator.1,
          ?_,
          ?_,
          ramanujan_tau_eq_euler_product_20,
          leech24_closed_add,
          leech24_closed_neg,
          leech24_even_norm_mod16,
          leech24_no_roots,
          leech24_minimal_shell_three_shapes,
          leech24_minimal_shell_card_196560,
          ramanujan_tau_hecke_and_deligne_20⟩
  · have hs : golayWeightSpectrum = (1, 759, 2576, 759, 1, 0) := golay_exact_weight_enumerator.1
    rw [hs]
    exact ⟨by decide, by decide⟩
  · rcases ramanujan_tau_exact_mod691_and_lehmer with ⟨h1, _, h3, _⟩
    exact ⟨h1, h3⟩

theorem t5_fibonacci_anyons_universal : T5_FibonacciAnyonsUniversal :=
  ⟨fib_coherence_hexagon_and_yang_baxter.1,
   fib_mac_lane_pentagon_matrix,
   fib_coherence_hexagon_and_yang_baxter.2.2.1,
   fib_coherence_hexagon_and_yang_baxter.2.2.2.1,
   fib_coherence_hexagon_and_yang_baxter.2.2.2.2,
   fib_braid_word_infinite_order,
   fib_braid_generators_unitary,
   fib_wordW_pow_unitary⟩

theorem t6_markov_cubic_tree : T6_MarkovCubicTree :=
  ⟨markov_strict_descent,
   markov_no_multiple_of_three,
   markov_positive_mod4_classification,
   markov_fibonacci_branch,
   markov_pell_branch,
   markov_uniqueness_divisor_obstruction,
   markov_reaches_root_111,
   markov_pairwise_coprime,
   markov_singular_triples,
   markov_binary_form_discriminant,
   hurwitz_golden_norm_barrier⟩

theorem t7_non_vacuity_and_adversarial : T7_NonVacuityAndAdversarialRefutations :=
  ⟨witness_pillar2_s6_nijenhuis_and_g2,
   refute_octonion_associativity,
   refute_sedenion_16_square_law,
   refute_fibonacci_finite_order,
   refute_perturbed_fano_degen_graves,
   refute_perturbed_twoE8_without_mod4,
   refute_perturbed_fibF_involution_and_pentagon,
   refute_perturbed_leech24_without_sum_mod8⟩

theorem prove_all_octonionica_theorems : AllOctonionicaTheorems :=
  ⟨t1_octonions_and_sedenions,
   t2_g2_and_s6_nijenhuis,
   t3_albert_jordan_27d,
   t4_e8_golay_leech_ramanujan,
   t5_fibonacci_anyons_universal,
   t6_markov_cubic_tree,
   t7_non_vacuity_and_adversarial⟩

end

end Octonionica.Solution
