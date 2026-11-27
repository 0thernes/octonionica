module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec

/-!
# Pillar V — Non-Abelian Fibonacci Anyons over Exact `Z[phi] ⊂ Z[zeta_10]`,
  Mac Lane Pentagon & Hexagon Coherence, Artin `B_3` Yang-Baxter, and
  Galois-Conjugate Infinite-Order Braiding Theorem (`ALG-065`, `CM-011`)
-/

namespace Octonionica.FibonacciAnyons

open Octonionica.Spec

@[expose] public section

theorem golden_phi_identities :
    Golden.mul Golden.phi Golden.phi = Golden.add Golden.phi Golden.one ∧
    Golden.mul Golden.phi Golden.phiInv = Golden.one := by
  decide

/-- Exact Galois conjugation `σ : Z[phi] → Z[phi]` (`phi ↦ 1 - phi`) is a ring automorphism. -/
theorem golden_galois_hom (x y : Golden) :
    Golden.galoisConj (Golden.add x y) = Golden.add (Golden.galoisConj x) (Golden.galoisConj y) ∧
    Golden.galoisConj (Golden.sub x y) = Golden.sub (Golden.galoisConj x) (Golden.galoisConj y) ∧
    Golden.galoisConj (Golden.mul x y) = Golden.mul (Golden.galoisConj x) (Golden.galoisConj y) := by
  cases x; cases y
  refine ⟨?_, ?_, ?_⟩ <;> (simp [Golden.galoisConj, Golden.add, Golden.sub, Golden.mul]; grind)

/-- Canonical ring embedding `Z[phi] ↪ Z[zeta_10]` is an injective homomorphism. -/
theorem cyc10_ofGolden_hom (x y : Golden) :
    Cyc10.ofGolden (Golden.add x y) = Cyc10.add (Cyc10.ofGolden x) (Cyc10.ofGolden y) ∧
    Cyc10.ofGolden (Golden.sub x y) = Cyc10.sub (Cyc10.ofGolden x) (Cyc10.ofGolden y) ∧
    Cyc10.ofGolden (Golden.mul x y) = Cyc10.mul (Cyc10.ofGolden x) (Cyc10.ofGolden y) := by
  cases x; cases y
  refine ⟨?_, ?_, ?_⟩ <;> (simp [Cyc10.ofGolden, Cyc10.add, Cyc10.sub, Cyc10.mul, Golden.add, Golden.sub, Golden.mul]; grind)

theorem cyc10_ofGolden_injective (x y : Golden) (h : Cyc10.ofGolden x = Cyc10.ofGolden y) : x = y := by
  cases x; cases y
  simp [Cyc10.ofGolden] at h
  grind

private theorem cycZ_pow2 : Cyc10.pow Cyc10.z 2 = ⟨0, 0, 1, 0⟩ := by decide
private theorem cycZ_pow3 : Cyc10.pow Cyc10.z 3 = ⟨0, 0, 0, 1⟩ := by
  change Cyc10.mul (Cyc10.pow Cyc10.z 2) Cyc10.z = _; rw [cycZ_pow2]; decide
private theorem cycZ_pow4 : Cyc10.pow Cyc10.z 4 = ⟨-1, 1, -1, 1⟩ := by
  change Cyc10.mul (Cyc10.pow Cyc10.z 3) Cyc10.z = _; rw [cycZ_pow3]; decide
private theorem cycZ_pow5 : Cyc10.pow Cyc10.z 5 = ⟨-1, 0, 0, 0⟩ := by
  change Cyc10.mul (Cyc10.pow Cyc10.z 4) Cyc10.z = _; rw [cycZ_pow4]; decide
private theorem cycZ_pow6 : Cyc10.pow Cyc10.z 6 = ⟨0, -1, 0, 0⟩ := by
  change Cyc10.mul (Cyc10.pow Cyc10.z 5) Cyc10.z = _; rw [cycZ_pow5]; decide
private theorem cycZ_pow7 : Cyc10.pow Cyc10.z 7 = ⟨0, 0, -1, 0⟩ := by
  change Cyc10.mul (Cyc10.pow Cyc10.z 6) Cyc10.z = _; rw [cycZ_pow6]; decide
private theorem cycZ_pow8 : Cyc10.pow Cyc10.z 8 = ⟨0, 0, 0, -1⟩ := by
  change Cyc10.mul (Cyc10.pow Cyc10.z 7) Cyc10.z = _; rw [cycZ_pow7]; decide
private theorem cycZ_pow9 : Cyc10.pow Cyc10.z 9 = ⟨1, -1, 1, -1⟩ := by
  change Cyc10.mul (Cyc10.pow Cyc10.z 8) Cyc10.z = _; rw [cycZ_pow8]; decide
private theorem cycZ_pow10 : Cyc10.pow Cyc10.z 10 = ⟨1, 0, 0, 0⟩ := by
  change Cyc10.mul (Cyc10.pow Cyc10.z 9) Cyc10.z = _; rw [cycZ_pow9]; decide

theorem cyc10_roots_of_unity :
    Cyc10.pow Cyc10.z 5 = Cyc10.neg Cyc10.one ∧
    Cyc10.pow Cyc10.z 10 = Cyc10.one ∧
    Cyc10.ofGolden Golden.phi = Cyc10.add Cyc10.z (Cyc10.pow Cyc10.z 9) := by
  rw [cycZ_pow5, cycZ_pow10, cycZ_pow9]; decide

private theorem fibR_val : fibR = ⟨⟨0, -1, 0, 0⟩, Cyc10.zero, Cyc10.zero, ⟨0, 0, 0, 1⟩⟩ := by
  unfold fibR; rw [cycZ_pow6, cycZ_pow3]
private theorem fibRInv_val : fibRInv = ⟨⟨-1, 1, -1, 1⟩, Cyc10.zero, Cyc10.zero, ⟨0, 0, -1, 0⟩⟩ := by
  unfold fibRInv; rw [cycZ_pow4, cycZ_pow7]
private theorem fibSigma2_val :
    fibSigma2 = ⟨⟨0, -1, 1, 0⟩, ⟨0, -1, 1, -1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 1⟩⟩ := by
  unfold fibSigma2; rw [fibR_val]; decide
private theorem fibSigma2Inv_val :
    fibSigma2Inv = ⟨⟨-1, 1, -1, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, -1, 1⟩⟩ := by
  unfold fibSigma2Inv; rw [fibRInv_val]; decide
private theorem fibWordW_val :
    fibWordW = ⟨⟨0, 1, -1, 1⟩, ⟨0, 1, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨1, -1, 0, 0⟩⟩ := by
  unfold fibWordW fibSigma1; rw [fibR_val, fibSigma2Inv_val]; decide

/-- Exact Fibonacci `F`-matrix involution (`F² = I`), `R`-matrix inverses,
    BOTH exact Hexagon Coherence Equations (`R F R = z^6 F R⁻¹ F` and `R⁻¹ F R⁻¹ = z^4 F R F`),
    and exact Artin `B_3` Yang-Baxter braiding (`σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2`). -/
theorem fib_coherence_hexagon_and_yang_baxter :
    mat2MulCyc fibF fibF = mat2IdCyc ∧
    mat2MulCyc fibR fibRInv = mat2IdCyc ∧
    mat2MulCyc (mat2MulCyc fibR fibF) fibR =
      mat2ScCyc (Cyc10.pow Cyc10.z 6) (mat2MulCyc (mat2MulCyc fibF fibRInv) fibF) ∧
    mat2MulCyc (mat2MulCyc fibRInv fibF) fibRInv =
      mat2ScCyc (Cyc10.pow Cyc10.z 4) (mat2MulCyc (mat2MulCyc fibF fibR) fibF) ∧
    mat2MulCyc (mat2MulCyc fibSigma1 fibSigma2) fibSigma1 =
      mat2MulCyc (mat2MulCyc fibSigma2 fibSigma1) fibSigma2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rw [fibR_val, fibRInv_val]; decide
  · rw [fibR_val, fibRInv_val, cycZ_pow6]; decide
  · rw [fibR_val, fibRInv_val, cycZ_pow4]; decide
  · unfold fibSigma1; rw [fibR_val, fibSigma2_val]; decide

/-- Exact 3×3 Matrix Mac Lane Pentagon Coherence on `Hom(τ, τ^{⊗4})` built DIRECTLY from `fibF`:
    the 2-step associator path `M2(fibF) * M1(fibF)` equals the 3-step associator path
    `R3(fibF) * M1(fibF) * M2(fibF)` identically over `Z[zeta_10]`. -/
theorem fib_mac_lane_pentagon_matrix :
    mat3MulCyc (fibPentM2 fibF) (fibPentM1 fibF) =
      mat3MulCyc (fibPentR3 fibF) (mat3MulCyc (fibPentM1 fibF) (fibPentM2 fibF)) := by
  decide

/-- Five scalar pentagon component identities over `Z[phi]` for `p = φ⁻¹` (retained alongside the
    direct 3×3 matrix equation `fib_mac_lane_pentagon_matrix` built from `fibF` above). -/
theorem fib_mac_lane_pentagon_exact :
    let p := Golden.phiInv
    let np := Golden.neg p
    let z := Golden.zero
    let o := Golden.one
    Golden.mul p o = p ∧
    Golden.add (Golden.mul p o) (Golden.mul np np) = o ∧
    Golden.add (Golden.mul p p) (Golden.mul p np) = z ∧
    Golden.add (Golden.mul o p) (Golden.mul np o) = z ∧
    Golden.mul np np = Golden.add (Golden.mul p o) (Golden.mul np (Golden.mul np np)) := by
  decide

/-- Exact determinant `1` and real golden trace `2 - φ` of the non-abelian braid word `W = σ_1 σ_2^{-1}`. -/
theorem fib_wordW_det_and_trace :
    mat2DetCyc fibWordW = Cyc10.one ∧
    mat2TrCyc fibWordW = Cyc10.ofGolden ⟨2, -1⟩ := by
  rw [fibWordW_val]; decide

/-- Exact 2×2 Cayley-Hamilton relation for `W = σ_1 σ_2^{-1}`: `W² = Tr(W) * W - I`. -/
private theorem fib_wordW_cayley_hamilton :
    mat2MulCyc fibWordW fibWordW =
      ⟨Cyc10.sub (Cyc10.mul (mat2TrCyc fibWordW) fibWordW.a00) Cyc10.one,
       Cyc10.mul (mat2TrCyc fibWordW) fibWordW.a01,
       Cyc10.mul (mat2TrCyc fibWordW) fibWordW.a10,
       Cyc10.sub (Cyc10.mul (mat2TrCyc fibWordW) fibWordW.a11) Cyc10.one⟩ := by
  rw [fibWordW_val]; decide

private theorem cyc_mul_comm (x y : Cyc10) : Cyc10.mul x y = Cyc10.mul y x := by
  cases x; cases y; simp only [Cyc10.mul]; congr 1 <;> grind

private theorem cyc_mul_assoc (x y z : Cyc10) :
    Cyc10.mul (Cyc10.mul x y) z = Cyc10.mul x (Cyc10.mul y z) := by
  cases x; cases y; cases z; simp only [Cyc10.mul]; congr 1 <;> grind

private theorem cyc_mul_add_l (x y z : Cyc10) :
    Cyc10.mul (Cyc10.add x y) z = Cyc10.add (Cyc10.mul x z) (Cyc10.mul y z) := by
  cases x; cases y; cases z; simp only [Cyc10.mul, Cyc10.add]; congr 1 <;> grind

private theorem cyc_mul_add_r (x y z : Cyc10) :
    Cyc10.mul x (Cyc10.add y z) = Cyc10.add (Cyc10.mul x y) (Cyc10.mul x z) := by
  cases x; cases y; cases z; simp only [Cyc10.mul, Cyc10.add]; congr 1 <;> grind

private theorem cyc_mul_sub_r (x y z : Cyc10) :
    Cyc10.mul x (Cyc10.sub y z) = Cyc10.sub (Cyc10.mul x y) (Cyc10.mul x z) := by
  cases x; cases y; cases z; simp only [Cyc10.mul, Cyc10.sub]; congr 1 <;> grind

private theorem cyc_mul_one (x : Cyc10) : Cyc10.mul x Cyc10.one = x := by
  cases x; simp [Cyc10.mul, Cyc10.one]

private theorem cyc_mul_rot (t x y : Cyc10) :
    Cyc10.mul x (Cyc10.mul t y) = Cyc10.mul t (Cyc10.mul x y) := by
  rw [← cyc_mul_assoc, cyc_mul_comm x t, cyc_mul_assoc]

/-- Pure `Cyc10` ring linearity proof of exact trace recurrence for `W^k` (zero coordinate explosion). -/
private theorem mat2_mul_step_tr (A : Mat2 Cyc10) :
    mat2TrCyc (mat2MulCyc A (mat2MulCyc fibWordW fibWordW)) =
      Cyc10.sub (Cyc10.mul (mat2TrCyc fibWordW) (mat2TrCyc (mat2MulCyc A fibWordW))) (mat2TrCyc A) := by
  rw [fib_wordW_cayley_hamilton]
  unfold mat2TrCyc mat2MulCyc
  simp only [cyc_mul_sub_r, cyc_mul_add_r, cyc_mul_one]
  rw [cyc_mul_rot (Cyc10.add fibWordW.a00 fibWordW.a11) A.a00 fibWordW.a00,
      cyc_mul_rot (Cyc10.add fibWordW.a00 fibWordW.a11) A.a01 fibWordW.a10,
      cyc_mul_rot (Cyc10.add fibWordW.a00 fibWordW.a11) A.a10 fibWordW.a01,
      cyc_mul_rot (Cyc10.add fibWordW.a00 fibWordW.a11) A.a11 fibWordW.a11]
  generalize Cyc10.mul (Cyc10.add fibWordW.a00 fibWordW.a11) (Cyc10.mul A.a00 fibWordW.a00) = t1
  generalize Cyc10.mul (Cyc10.add fibWordW.a00 fibWordW.a11) (Cyc10.mul A.a01 fibWordW.a10) = t2
  generalize Cyc10.mul (Cyc10.add fibWordW.a00 fibWordW.a11) (Cyc10.mul A.a10 fibWordW.a01) = t3
  generalize Cyc10.mul (Cyc10.add fibWordW.a00 fibWordW.a11) (Cyc10.mul A.a11 fibWordW.a11) = t4
  cases t1; cases t2; cases t3; cases t4; cases A.a00; cases A.a11
  simp [Cyc10.add, Cyc10.sub]
  grind

private theorem mat2_mul_assoc_cyc (A B C : Mat2 Cyc10) :
    mat2MulCyc (mat2MulCyc A B) C = mat2MulCyc A (mat2MulCyc B C) := by
  have hcadd_rearr : ∀ (p q r s : Cyc10), Cyc10.add (Cyc10.add p q) (Cyc10.add r s) = Cyc10.add (Cyc10.add p r) (Cyc10.add q s) := by
    intro p q r s; cases p; cases q; cases r; cases s; simp [Cyc10.add]; grind
  unfold mat2MulCyc
  simp only [cyc_mul_add_l, cyc_mul_add_r, cyc_mul_assoc]
  congr 1 <;> exact hcadd_rearr _ _ _ _

/-- Universal exact trace formula for ALL powers `k ∈ N`: `Tr(W^k) = ofGolden(fibTrace k)`. -/
theorem fib_wordW_pow_trace (k : Nat) :
    mat2TrCyc (mat2PowCyc fibWordW k) = Cyc10.ofGolden (fibTrace k) := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => simp only [mat2PowCyc, fibTrace]; rw [fibWordW_val]; decide
    | m + 2 =>
      have hpow : mat2PowCyc fibWordW (m + 2) = mat2MulCyc (mat2PowCyc fibWordW m) (mat2MulCyc fibWordW fibWordW) := by
        simp [mat2PowCyc, mat2_mul_assoc_cyc]
      rw [hpow, mat2_mul_step_tr]
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have htrW : mat2TrCyc fibWordW = Cyc10.ofGolden ⟨2, -1⟩ := fib_wordW_det_and_trace.2
      have hstep : mat2MulCyc (mat2PowCyc fibWordW m) fibWordW = mat2PowCyc fibWordW (m + 1) := rfl
      rw [hstep, hm1, hm0, htrW]
      simp only [fibTrace]
      rw [(cyc10_ofGolden_hom _ _).2.1, (cyc10_ofGolden_hom _ _).2.2]

/-- Galois conjugation sends `fibTrace k` identically to `fibConjTrace k` for ALL `k ∈ N`. -/
theorem fib_galois_conj_trace (k : Nat) :
    Golden.galoisConj (fibTrace k) = fibConjTrace k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      simp only [fibTrace, fibConjTrace]
      rw [(golden_galois_hom _ _).2.1, (golden_galois_hom _ _).2.2, ih (m + 1) (by omega), ih m (by omega)]
      have h1 : Golden.galoisConj ⟨2, -1⟩ = ⟨1, 1⟩ := by decide
      rw [h1]

/-- Elementary positive-cone induction: the Galois-conjugated trace `(a_k, b_k) = σ(Tr(W^k))`
    stays non-negative and has strictly increasing `b_k ≥ 1` and `a_k + b_k` for ALL `k ≥ 1`. -/
theorem fib_conj_trace_strict_growth (k : Nat) (hk : 1 ≤ k) :
    0 ≤ (fibConjTrace k).a ∧
    1 ≤ (fibConjTrace k).b ∧
    0 ≤ (fibConjTrace (k + 1)).a ∧
    (fibConjTrace k).b + 1 ≤ (fibConjTrace (k + 1)).b ∧
    (fibConjTrace k).a + (fibConjTrace k).b + 1 ≤ (fibConjTrace (k + 1)).a + (fibConjTrace (k + 1)).b := by
  induction k with
  | zero => omega
  | succ m ih =>
    match m with
    | 0 => decide
    | n + 1 =>
      have prev := ih (by omega)
      have hstep : fibConjTrace (n + 3) =
          ⟨(fibConjTrace (n + 2)).a + (fibConjTrace (n + 2)).b - (fibConjTrace (n + 1)).a,
           (fibConjTrace (n + 2)).a + 2 * (fibConjTrace (n + 2)).b - (fibConjTrace (n + 1)).b⟩ := by
        simp [fibConjTrace, Golden.sub, Golden.mul]
        grind
      have hn2 : n + 1 + 1 = n + 2 := by omega
      have hn3 : n + 1 + 1 + 1 = n + 3 := by omega
      rw [hn2] at prev
      rw [hn2, hn3, hstep]
      simp only
      omega

/-- **Universal Galois-Conjugate Infinite-Order Theorem for Fibonacci Anyon Braiding (`CM-011`):**
    For EVERY positive integer `k ≥ 1`, `(σ_1 σ_2^{-1})^k ≠ I_2`!
    Proves unconditionally (with zero floating-point or real-analytic approximations) that the
    non-abelian Fibonacci anyon braid representation has strictly infinite order, separating it
    algebraically from finite-order Clifford/Ising Majorana braiding. -/
theorem fib_braid_word_infinite_order (k : Nat) (hk : 1 ≤ k) :
    mat2PowCyc fibWordW k ≠ mat2IdCyc := by
  intro heq
  have htr := congrArg mat2TrCyc heq
  rw [fib_wordW_pow_trace k] at htr
  have hid : mat2TrCyc mat2IdCyc = Cyc10.ofGolden ⟨2, 0⟩ := by decide
  rw [hid] at htr
  have hg := cyc10_ofGolden_injective _ _ htr
  have hconj := congrArg Golden.galoisConj hg
  rw [fib_galois_conj_trace k] at hconj
  have h2 : Golden.galoisConj ⟨2, 0⟩ = ⟨2, 0⟩ := by decide
  rw [h2] at hconj
  have hb : (fibConjTrace k).b = 0 := congrArg Golden.b hconj
  have hgrow := (fib_conj_trace_strict_growth k hk).2.1
  omega

/-- Complex conjugation `z ↦ z^{-1}` on `Z[zeta_10]` is an involutive ring automorphism fixing `Z[phi]`. -/
theorem cyc10_conj_involution_hom (x y : Cyc10) (g : Golden) :
    Cyc10.conj (Cyc10.conj x) = x ∧
    Cyc10.conj (Cyc10.add x y) = Cyc10.add (Cyc10.conj x) (Cyc10.conj y) ∧
    Cyc10.conj (Cyc10.mul x y) = Cyc10.mul (Cyc10.conj x) (Cyc10.conj y) ∧
    Cyc10.conj (Cyc10.ofGolden g) = Cyc10.ofGolden g := by
  cases x; cases y; cases g
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Cyc10.conj, Cyc10.add, Cyc10.mul, Cyc10.ofGolden, Cyc10.mk.injEq];
     exact ⟨by grind, by grind, by grind, by grind⟩)

private theorem mat2Dag_mul_cyc (A B : Mat2 Cyc10) :
    mat2DagCyc (mat2MulCyc A B) = mat2MulCyc (mat2DagCyc B) (mat2DagCyc A) := by
  unfold mat2DagCyc mat2MulCyc
  have hadd := fun p q => (cyc10_conj_involution_hom p q Golden.zero).2.1
  have hmul := fun p q => (cyc10_conj_involution_hom p q Golden.zero).2.2.1
  have hcm : ∀ p q r s : Cyc10,
      Cyc10.add (Cyc10.mul p q) (Cyc10.mul r s) = Cyc10.add (Cyc10.mul q p) (Cyc10.mul s r) := fun p q r s => by
    rw [cyc_mul_comm p q, cyc_mul_comm r s]
  simp only [hadd, hmul, Mat2.mk.injEq]
  exact ⟨hcm _ _ _ _, hcm _ _ _ _, hcm _ _ _ _, hcm _ _ _ _⟩

/-- **Exact Algebraic `U(2)` Unitarity of Fibonacci Anyon Braiding over `Z[zeta_10]` (`v1.3.0`):**
    With respect to the exact positive-definite Hermitian metric `H = diag(1, φ^{-1})`,
    `F`, `R`, `σ_1`, `σ_2`, and `W = σ_1 σ_2^{-1}` satisfy `M^* H M = H` with ZERO axioms,
    and every power `W^k` (`k ∈ N`) preserves `H` identically! -/
theorem fib_braid_generators_unitary :
    mat2MulCyc (mat2MulCyc (mat2DagCyc fibF) fibMetricH) fibF = fibMetricH ∧
    mat2MulCyc (mat2MulCyc (mat2DagCyc fibR) fibMetricH) fibR = fibMetricH ∧
    mat2MulCyc (mat2MulCyc (mat2DagCyc fibSigma1) fibMetricH) fibSigma1 = fibMetricH ∧
    mat2MulCyc (mat2MulCyc (mat2DagCyc fibSigma2) fibMetricH) fibSigma2 = fibMetricH ∧
    mat2MulCyc (mat2MulCyc (mat2DagCyc fibWordW) fibMetricH) fibWordW = fibMetricH := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [fibR_val]; decide
  · unfold fibSigma1; rw [fibR_val]; decide
  · rw [fibSigma2_val]; decide
  · rw [fibWordW_val]; decide

theorem fib_wordW_pow_unitary (k : Nat) :
    mat2MulCyc (mat2MulCyc (mat2DagCyc (mat2PowCyc fibWordW k)) fibMetricH) (mat2PowCyc fibWordW k) =
      fibMetricH := by
  induction k with
  | zero => decide
  | succ m ih =>
    simp only [mat2PowCyc]
    rw [mat2Dag_mul_cyc]
    rw [mat2_mul_assoc_cyc (mat2DagCyc fibWordW) (mat2DagCyc (mat2PowCyc fibWordW m)) fibMetricH]
    rw [mat2_mul_assoc_cyc (mat2DagCyc fibWordW) _ (mat2MulCyc (mat2PowCyc fibWordW m) fibWordW)]
    rw [← mat2_mul_assoc_cyc (mat2MulCyc (mat2DagCyc (mat2PowCyc fibWordW m)) fibMetricH) (mat2PowCyc fibWordW m) fibWordW]
    rw [ih]
    rw [← mat2_mul_assoc_cyc (mat2DagCyc fibWordW) fibMetricH fibWordW]
    exact fib_braid_generators_unitary.2.2.2.2

end

end Octonionica.FibonacciAnyons
