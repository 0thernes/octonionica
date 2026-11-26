module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs
public import Solution
public import PalomarSolution

/-!
# Exhaustive Kernel Axiom Audit (`VerifyAxioms.lean`)

Prints exact kernel axiom dependencies for every theorem across all 6 pillars,
NonVacuity witnesses, AdversarialTests refutations, and Palomar comparator targets.
Allowed axioms strictly within `[propext, Classical.choice, Quot.sound]` (or zero axioms).
-/

-- Pillar I: Fano-Plane Octonions O(Z) & Cayley-Dickson Sedenions S(Z)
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

-- Pillar II: 7D Cross Product, G2 3-Form & Derivations, S^6 Nijenhuis Obstruction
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

-- Pillar III: 27D Exceptional Albert Jordan Algebra J_3(O) & OP^2
#print axioms Octonionica.AlbertJordan.albert_mul2_comm
#print axioms Octonionica.AlbertJordan.albert_mul2_add_right
#print axioms Octonionica.AlbertJordan.albert_mul2_smul_right
#print axioms Octonionica.AlbertJordan.albert_mul2_id_right
#print axioms Octonionica.AlbertJordan.albert_two_adjoint_eq_quad
#print axioms Octonionica.AlbertJordan.albert_freudenthal_adjoint_identity
#print axioms Octonionica.AlbertJordan.albert_cubic_cayley_hamilton
#print axioms Octonionica.AlbertJordan.albert_op2_primitive_idempotent
#print axioms Octonionica.AlbertJordan.albert_exceptional_jordan_identity_witness

-- Pillar IV: E8 Lattice, Extended Golay [24,12,8], Leech 196560 & Ramanujan tau
#print axioms Octonionica.E8GolayMoonshine.two_e8_closed_add
#print axioms Octonionica.E8GolayMoonshine.two_e8_closed_neg
#print axioms Octonionica.E8GolayMoonshine.two_e8_even_norm_mod8
#print axioms Octonionica.E8GolayMoonshine.e8_cartan_det_one
#print axioms Octonionica.E8GolayMoonshine.e8_kissing_number_240
#print axioms Octonionica.E8GolayMoonshine.golay_generator_self_dual
#print axioms Octonionica.E8GolayMoonshine.golay_exact_weight_enumerator
#print axioms Octonionica.E8GolayMoonshine.leech_kissing_number_and_moonshine
#print axioms Octonionica.E8GolayMoonshine.ramanujan_tau_exact_mod691_and_lehmer

-- Pillar V: Non-Abelian Fibonacci Anyons over Z[phi] ⊂ Z[zeta_10]
#print axioms Octonionica.FibonacciAnyons.golden_phi_identities
#print axioms Octonionica.FibonacciAnyons.golden_galois_hom
#print axioms Octonionica.FibonacciAnyons.cyc10_ofGolden_hom
#print axioms Octonionica.FibonacciAnyons.cyc10_ofGolden_injective
#print axioms Octonionica.FibonacciAnyons.cyc10_roots_of_unity
#print axioms Octonionica.FibonacciAnyons.fib_coherence_hexagon_and_yang_baxter
#print axioms Octonionica.FibonacciAnyons.fib_mac_lane_pentagon_exact
#print axioms Octonionica.FibonacciAnyons.fib_wordW_det_and_trace
#print axioms Octonionica.FibonacciAnyons.fib_wordW_pow_trace
#print axioms Octonionica.FibonacciAnyons.fib_galois_conj_trace
#print axioms Octonionica.FibonacciAnyons.fib_conj_trace_strict_growth
#print axioms Octonionica.FibonacciAnyons.fib_braid_word_infinite_order

-- Pillar VI: Markov Cubic Tree, Fibonacci/Pell Branches & Uniqueness Obstructions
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

-- Non-Vacuity Witnesses (7)
#print axioms Octonionica.NonVacuity.witness_pillar1_oct_and_sed
#print axioms Octonionica.NonVacuity.witness_pillar2_s6_nijenhuis_and_g2
#print axioms Octonionica.NonVacuity.witness_pillar3_albert_and_op2
#print axioms Octonionica.NonVacuity.witness_pillar4_e8_spinor_and_golay
#print axioms Octonionica.NonVacuity.witness_pillar5_fibonacci_braiding
#print axioms Octonionica.NonVacuity.witness_pillar6_markov_non_fib_pell
#print axioms Octonionica.NonVacuity.non_vacuity_master_conjunction

-- Adversarial False-Variant Refutations (7)
#print axioms Octonionica.AdversarialTests.refute_octonion_associativity
#print axioms Octonionica.AdversarialTests.refute_sedenion_16_square_law
#print axioms Octonionica.AdversarialTests.refute_7d_jacobi_and_s6_integrability
#print axioms Octonionica.AdversarialTests.refute_albert_associativity
#print axioms Octonionica.AdversarialTests.refute_golay_other_weights_and_abelian_g2
#print axioms Octonionica.AdversarialTests.refute_fibonacci_finite_order
#print axioms Octonionica.AdversarialTests.refute_markov_forbidden_residues

-- Palomar Comparator Targets (8)
#print axioms Octonionica.Palomar.t1_octonions_moufang_and_sedenions
#print axioms Octonionica.Palomar.t2_g2_cross_product_and_s6_nijenhuis
#print axioms Octonionica.Palomar.t3_albert_jordan_and_freudenthal_cubic
#print axioms Octonionica.Palomar.t4_e8_golay_leech_and_ramanujan_tau
#print axioms Octonionica.Palomar.t5_fibonacci_anyons_coherence_and_infinite_order
#print axioms Octonionica.Palomar.t6_markov_tree_and_uniqueness_obstructions
#print axioms Octonionica.Palomar.t7_non_vacuity_sanity
#print axioms Octonionica.Palomar.prove_all_octonionica_theorems
