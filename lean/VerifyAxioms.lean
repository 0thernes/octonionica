module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Lean
public import OctonionicaProofs
public import Solution
public import PalomarSolution

/-!
# Exhaustive Kernel Axiom Audit (`VerifyAxioms.lean`)

1. Prints exact kernel axiom dependencies (`#print axioms`) for ALL 147 non-private theorems
   across `Spec`, Pillars I–VI, `NonVacuity` (8), `AdversarialTests` (11), `Solution` (8),
   and `PalomarSolution` (8).
2. Runs an exhaustive metaprogrammatic `Lean.collectAxioms` sweep over EVERY declaration
   (public AND private) in the `Octonionica.*` namespace, failing elaboration if ANY
   declaration depends on any axiom outside `{propext, Classical.choice, Quot.sound}`.
-/

-- Specification Helper (1)
#print axioms Octonionica.Spec.int_sq_nonneg

-- Pillar I: Fano-Plane Octonions O(Z) & Cayley-Dickson Sedenions S(Z) (16)
#print axioms Octonionica.OctonionsSedenions.oct_normSq_nonneg
#print axioms Octonionica.OctonionsSedenions.oct_degen_graves_eight_square
#print axioms Octonionica.OctonionsSedenions.oct_conj_mul
#print axioms Octonionica.OctonionsSedenions.oct_mul_conj_self
#print axioms Octonionica.OctonionsSedenions.oct_strictly_non_associative
#print axioms Octonionica.OctonionsSedenions.oct_left_alternative
#print axioms Octonionica.OctonionsSedenions.oct_right_alternative
#print axioms Octonionica.OctonionsSedenions.oct_flexible
#print axioms Octonionica.OctonionsSedenions.oct_re_associative
#print axioms Octonionica.OctonionsSedenions.oct_left_moufang
#print axioms Octonionica.OctonionsSedenions.oct_right_moufang
#print axioms Octonionica.OctonionsSedenions.oct_middle_moufang
#print axioms Octonionica.OctonionsSedenions.sedenion_zero_divisor_collapse
#print axioms Octonionica.OctonionsSedenions.sedenion_infinite_zero_divisor_family
#print axioms Octonionica.OctonionsSedenions.sedenion_annihilator_basis_zero
#print axioms Octonionica.OctonionsSedenions.sedenion_annihilator_iff_unique_basis4

-- Pillar II: 7D Cross Product, G2 3-Form & Full Rank-14 Derivations, Harvey-Lawson Calibration, S^6 Nijenhuis (28)
#print axioms Octonionica.G2AndS6Nijenhuis.cross7_skew
#print axioms Octonionica.G2AndS6Nijenhuis.cross7_ortho_left
#print axioms Octonionica.G2AndS6Nijenhuis.cross7_ortho_right
#print axioms Octonionica.G2AndS6Nijenhuis.cross7_lagrange_norm
#print axioms Octonionica.G2AndS6Nijenhuis.phi3_totally_skew
#print axioms Octonionica.G2AndS6Nijenhuis.malcev_jacobi_associator_defect
#print axioms Octonionica.G2AndS6Nijenhuis.cross7_violates_jacobi
#print axioms Octonionica.G2AndS6Nijenhuis.g2_derivA_leibniz
#print axioms Octonionica.G2AndS6Nijenhuis.g2_derivB_leibniz
#print axioms Octonionica.G2AndS6Nijenhuis.g2_derivs_noncommuting
#print axioms Octonionica.G2AndS6Nijenhuis.s6_almost_complex_sq
#print axioms Octonionica.G2AndS6Nijenhuis.s6_strictly_nearly_kahler
#print axioms Octonionica.G2AndS6Nijenhuis.s6_nijenhuis_exact_formula
#print axioms Octonionica.G2AndS6Nijenhuis.s6_nablaJ_tangent
#print axioms Octonionica.G2AndS6Nijenhuis.s6_nablaJ_normSq
#print axioms Octonionica.G2AndS6Nijenhuis.s6_nijenhuis_universal_norm_obstruction
#print axioms Octonionica.G2AndS6Nijenhuis.s6_nijenhuis_nowhere_zero_on_complex_ortho
#print axioms Octonionica.G2AndS6Nijenhuis.g2_basis14_leibniz
#print axioms Octonionica.G2AndS6Nijenhuis.g2_coords_linComb
#print axioms Octonionica.G2AndS6Nijenhuis.g2_basis14_linear_independent
#print axioms Octonionica.G2AndS6Nijenhuis.g2_deriv_iff_unique_basis14_comb
#print axioms Octonionica.G2AndS6Nijenhuis.g2_deriv_bracket_closed
#print axioms Octonionica.G2AndS6Nijenhuis.g2_deriv_preserves_phi3
#print axioms Octonionica.G2AndS6Nijenhuis.phi3_harvey_lawson_calibration_identity
#print axioms Octonionica.G2AndS6Nijenhuis.phi3_comass_one_calibration
#print axioms Octonionica.G2AndS6Nijenhuis.g2_deriv_bracket_jacobi
#print axioms Octonionica.G2AndS6Nijenhuis.g2_cartan_rank2_commuting
#print axioms Octonionica.G2AndS6Nijenhuis.g2_trace_form_negative_definite

-- Pillar III: 27D Exceptional Albert Jordan Algebra J_3(O), Universal Jordan Identity & Peirce Primitivity (12)
#print axioms Octonionica.AlbertJordan.albert_mul2_comm
#print axioms Octonionica.AlbertJordan.albert_mul2_add_right
#print axioms Octonionica.AlbertJordan.albert_mul2_smul_right
#print axioms Octonionica.AlbertJordan.albert_mul2_id_right
#print axioms Octonionica.AlbertJordan.albert_two_adjoint_eq_quad
#print axioms Octonionica.AlbertJordan.albert_freudenthal_adjoint_identity
#print axioms Octonionica.AlbertJordan.albert_cubic_cayley_hamilton
#print axioms Octonionica.AlbertJordan.albert_op2_primitive_idempotent
#print axioms Octonionica.AlbertJordan.albert_exceptional_jordan_identity_witness
#print axioms Octonionica.AlbertJordan.albert_adjoint_jordan_assoc
#print axioms Octonionica.AlbertJordan.albert_universal_jordan_identity
#print axioms Octonionica.AlbertJordan.albert_op2_peirce_primitivity

-- Pillar IV: 2E8 Z-Basis, Extended Golay [24,12,8], 24D Conway Leech Lattice sqrt(8)*Lambda_24 (196,560 Bijection) & Ramanujan tau (24)
#print axioms Octonionica.E8GolayMoonshine.two_e8_closed_add
#print axioms Octonionica.E8GolayMoonshine.two_e8_closed_neg
#print axioms Octonionica.E8GolayMoonshine.two_e8_even_norm_mod8
#print axioms Octonionica.E8GolayMoonshine.e8_cartan_det_one
#print axioms Octonionica.E8GolayMoonshine.two_e8_basis_gram_eq_cartan
#print axioms Octonionica.E8GolayMoonshine.two_e8_basis_spans_uniquely
#print axioms Octonionica.E8GolayMoonshine.two_e8_minimal_shell_exact_240
#print axioms Octonionica.E8GolayMoonshine.e8_kissing_number_240
#print axioms Octonionica.E8GolayMoonshine.golay_generator_self_dual
#print axioms Octonionica.E8GolayMoonshine.golay_exact_weight_enumerator
#print axioms Octonionica.E8GolayMoonshine.leech_kissing_number_and_moonshine
#print axioms Octonionica.E8GolayMoonshine.ramanujan_tau_exact_mod691_and_lehmer
#print axioms Octonionica.E8GolayMoonshine.ramanujan_tau_eq_euler_product_20
#print axioms Octonionica.E8GolayMoonshine.golay_parity_xor
#print axioms Octonionica.E8GolayMoonshine.golay_parity_equiv_encode
#print axioms Octonionica.E8GolayMoonshine.golay_parity_weight_allowed
#print axioms Octonionica.E8GolayMoonshine.leech24_closed_add
#print axioms Octonionica.E8GolayMoonshine.leech24_closed_neg
#print axioms Octonionica.E8GolayMoonshine.leech24_even_norm_mod16
#print axioms Octonionica.E8GolayMoonshine.leech24_no_roots
#print axioms Octonionica.E8GolayMoonshine.leech24_minimal_shell_three_shapes
#print axioms Octonionica.E8GolayMoonshine.leech24_minimal_witnesses
#print axioms Octonionica.E8GolayMoonshine.ramanujan_tau_hecke_and_deligne_20
#print axioms Octonionica.E8GolayMoonshine.leech24_minimal_shell_card_196560

-- Pillar V: Non-Abelian Fibonacci Anyons over Z[phi] ⊂ Z[zeta_10] & Exact U(2) Unitarity (16)
#print axioms Octonionica.FibonacciAnyons.golden_phi_identities
#print axioms Octonionica.FibonacciAnyons.golden_galois_hom
#print axioms Octonionica.FibonacciAnyons.cyc10_ofGolden_hom
#print axioms Octonionica.FibonacciAnyons.cyc10_ofGolden_injective
#print axioms Octonionica.FibonacciAnyons.cyc10_roots_of_unity
#print axioms Octonionica.FibonacciAnyons.fib_coherence_hexagon_and_yang_baxter
#print axioms Octonionica.FibonacciAnyons.fib_mac_lane_pentagon_matrix
#print axioms Octonionica.FibonacciAnyons.fib_mac_lane_pentagon_exact
#print axioms Octonionica.FibonacciAnyons.fib_wordW_det_and_trace
#print axioms Octonionica.FibonacciAnyons.fib_wordW_pow_trace
#print axioms Octonionica.FibonacciAnyons.fib_galois_conj_trace
#print axioms Octonionica.FibonacciAnyons.fib_conj_trace_strict_growth
#print axioms Octonionica.FibonacciAnyons.fib_braid_word_infinite_order
#print axioms Octonionica.FibonacciAnyons.cyc10_conj_involution_hom
#print axioms Octonionica.FibonacciAnyons.fib_braid_generators_unitary
#print axioms Octonionica.FibonacciAnyons.fib_wordW_pow_unitary

-- Pillar VI: Markov Cubic Tree, Coprimality, Forms & Exact Hurwitz sqrt(5) Barrier (15)
#print axioms Octonionica.MarkovTree.markov_vieta_preserves
#print axioms Octonionica.MarkovTree.markov_vieta_involutive
#print axioms Octonionica.MarkovTree.markov_strict_descent
#print axioms Octonionica.MarkovTree.markov_no_multiple_of_three
#print axioms Octonionica.MarkovTree.markov_positive_mod4_classification
#print axioms Octonionica.MarkovTree.markov_no_three_mod_four
#print axioms Octonionica.MarkovTree.markov_fibonacci_branch
#print axioms Octonionica.MarkovTree.markov_pell_branch
#print axioms Octonionica.MarkovTree.markov_uniqueness_divisor_obstruction
#print axioms Octonionica.MarkovTree.markov_hurwitz_lagrange_barrier
#print axioms Octonionica.MarkovTree.markov_reaches_root_111
#print axioms Octonionica.MarkovTree.markov_pairwise_coprime
#print axioms Octonionica.MarkovTree.markov_singular_triples
#print axioms Octonionica.MarkovTree.markov_binary_form_discriminant
#print axioms Octonionica.MarkovTree.hurwitz_golden_norm_barrier

-- Non-Vacuity Witnesses (8)
#print axioms Octonionica.NonVacuity.witness_pillar1_oct_and_sed
#print axioms Octonionica.NonVacuity.witness_pillar2_s6_nijenhuis_and_g2
#print axioms Octonionica.NonVacuity.witness_pillar3_albert_and_op2
#print axioms Octonionica.NonVacuity.witness_pillar4_e8_spinor_and_golay
#print axioms Octonionica.NonVacuity.witness_pillar5_fibonacci_braiding
#print axioms Octonionica.NonVacuity.witness_pillar6_markov_non_fib_pell
#print axioms Octonionica.NonVacuity.non_vacuity_master_conjunction
#print axioms Octonionica.NonVacuity.witness_v130_closures

-- Adversarial False-Variant & Perturbed-Definition Refutations (11)
#print axioms Octonionica.AdversarialTests.refute_octonion_associativity
#print axioms Octonionica.AdversarialTests.refute_sedenion_16_square_law
#print axioms Octonionica.AdversarialTests.refute_7d_jacobi_and_s6_integrability
#print axioms Octonionica.AdversarialTests.refute_albert_associativity
#print axioms Octonionica.AdversarialTests.refute_golay_other_weights_and_abelian_g2
#print axioms Octonionica.AdversarialTests.refute_fibonacci_finite_order
#print axioms Octonionica.AdversarialTests.refute_markov_forbidden_residues
#print axioms Octonionica.AdversarialTests.refute_perturbed_fano_degen_graves
#print axioms Octonionica.AdversarialTests.refute_perturbed_twoE8_without_mod4
#print axioms Octonionica.AdversarialTests.refute_perturbed_fibF_involution_and_pentagon
#print axioms Octonionica.AdversarialTests.refute_perturbed_leech24_without_sum_mod8

-- Master Solution Discharges (8)
#print axioms Octonionica.Solution.t1_octonions_and_sedenions
#print axioms Octonionica.Solution.t2_g2_and_s6_nijenhuis
#print axioms Octonionica.Solution.t3_albert_jordan_27d
#print axioms Octonionica.Solution.t4_e8_golay_leech_ramanujan
#print axioms Octonionica.Solution.t5_fibonacci_anyons_universal
#print axioms Octonionica.Solution.t6_markov_cubic_tree
#print axioms Octonionica.Solution.t7_non_vacuity_and_adversarial
#print axioms Octonionica.Solution.prove_all_octonionica_theorems

-- Palomar Comparator Targets (8)
#print axioms Octonionica.Palomar.t1_octonions_moufang_and_sedenions
#print axioms Octonionica.Palomar.t2_g2_cross_product_and_s6_nijenhuis
#print axioms Octonionica.Palomar.t3_albert_jordan_and_freudenthal_cubic
#print axioms Octonionica.Palomar.t4_e8_golay_leech_and_ramanujan_tau
#print axioms Octonionica.Palomar.t5_fibonacci_anyons_coherence_and_infinite_order
#print axioms Octonionica.Palomar.t6_markov_tree_and_uniqueness_obstructions
#print axioms Octonionica.Palomar.t7_non_vacuity_sanity
#print axioms Octonionica.Palomar.prove_all_octonionica_theorems

-- Exhaustive Environment Sweep: verify EVERY declaration in Octonionica.* (public & private)
run_meta do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut violations : List String := []
  for (declName, _) in env.constants.map₁.toList do
    let s := declName.toString
    if s.startsWith "Octonionica." || s.startsWith "_private.OctonionicaProofs." then
      checked := checked + 1
      let axioms ← Lean.collectAxioms declName
      for ax in axioms do
        if !allowed.contains ax then
          violations := violations ++ [s!"{declName} uses forbidden axiom {ax}"]
  if !violations.isEmpty then
    throwError "EXHAUSTIVE AXIOM SWEEP FAILED:\n{String.intercalate "\n" violations}"
  Lean.logInfo s!"EXHAUSTIVE_AXIOM_SWEEP_PASS: {checked} Octonionica declarations checked; 0 forbidden axioms."
