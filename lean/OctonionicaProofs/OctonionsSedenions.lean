module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec

/-!
# Pillar I — Fano-Plane Octonions `O(Z)`, Degen-Graves 8-Square Law, All Three Moufang Identities,
  and Cayley-Dickson Sedenion `S(Z)` Zero-Divisor Catastrophe (`QM-020`)
-/

namespace Octonionica.OctonionsSedenions

open Octonionica.Spec

@[expose] public section

theorem oct_normSq_nonneg (x : Oct) : 0 ≤ Oct.normSq x := by
  unfold Oct.normSq
  have h0 := int_sq_nonneg x.e0
  have h1 := int_sq_nonneg x.e1
  have h2 := int_sq_nonneg x.e2
  have h3 := int_sq_nonneg x.e3
  have h4 := int_sq_nonneg x.e4
  have h5 := int_sq_nonneg x.e5
  have h6 := int_sq_nonneg x.e6
  have h7 := int_sq_nonneg x.e7
  omega

/-- Exact Degen-Graves 8-Square Composition Law: `N(x * y) = N(x) * N(y)` for all `x, y ∈ O(Z)`. -/
theorem oct_degen_graves_eight_square (x y : Oct) :
    Oct.normSq (Oct.mul x y) = Oct.normSq x * Oct.normSq y := by
  cases x; cases y
  simp [Oct.normSq, Oct.mul]
  grind

/-- Anti-involution of octonion conjugation: `conj(x * y) = conj(y) * conj(x)`. -/
theorem oct_conj_mul (x y : Oct) :
    Oct.conj (Oct.mul x y) = Oct.mul (Oct.conj y) (Oct.conj x) := by
  cases x; cases y
  simp [Oct.conj, Oct.mul]
  grind

/-- Exact norm-conjugate identity: `x * conj(x) = N(x) * 1` and `conj(x) * x = N(x) * 1`. -/
theorem oct_mul_conj_self (x : Oct) :
    Oct.mul x (Oct.conj x) = Oct.smul (Oct.normSq x) Oct.one ∧
    Oct.mul (Oct.conj x) x = Oct.smul (Oct.normSq x) Oct.one := by
  cases x
  constructor <;> (simp [Oct.mul, Oct.conj, Oct.smul, Oct.normSq, Oct.one]; grind)

/-- Strict non-associativity witness: `(e1 * e2) * e3 - e1 * (e2 * e3) = -2 * e6 ≠ 0`. -/
theorem oct_strictly_non_associative :
    Oct.assoc (Oct.basis 1) (Oct.basis 2) (Oct.basis 3) = Oct.smul (-2) (Oct.basis 6) ∧
    Oct.assoc (Oct.basis 1) (Oct.basis 2) (Oct.basis 3) ≠ Oct.zero := by
  decide

/-- Left, Right, and Flexible Alternativity of `O(Z)` for all `x, y ∈ O(Z)`. -/
theorem oct_left_alternative (x y : Oct) :
    Oct.mul x (Oct.mul x y) = Oct.mul (Oct.mul x x) y := by
  cases x; cases y
  simp [Oct.mul]
  grind

theorem oct_right_alternative (x y : Oct) :
    Oct.mul (Oct.mul x y) y = Oct.mul x (Oct.mul y y) := by
  cases x; cases y
  simp [Oct.mul]
  grind

theorem oct_flexible (x y : Oct) :
    Oct.mul (Oct.mul x y) x = Oct.mul x (Oct.mul y x) := by
  cases x; cases y
  simp [Oct.mul]
  grind

/-- Exact real-part associativity: `Re((x * y) * z) = Re(x * (y * z))` for all `x, y, z ∈ O(Z)`. -/
theorem oct_re_associative (x y z : Oct) :
    (Oct.mul (Oct.mul x y) z).e0 = (Oct.mul x (Oct.mul y z)).e0 := by
  cases x; cases y; cases z
  simp [Oct.mul]
  grind

-- ============================================================================
-- PURE-ALGEBRAIC DERIVATION OF ALL THREE MOUFANG IDENTITIES (ZERO DEGREE-4 EXPANSION)
-- ============================================================================

private theorem oct_mul_add_l (a b c : Oct) :
    Oct.mul (Oct.add a b) c = Oct.add (Oct.mul a c) (Oct.mul b c) := by
  cases a; cases b; cases c; simp [Oct.mul, Oct.add]; grind

private theorem oct_mul_add_r (a b c : Oct) :
    Oct.mul a (Oct.add b c) = Oct.add (Oct.mul a b) (Oct.mul a c) := by
  cases a; cases b; cases c; simp [Oct.mul, Oct.add]; grind

private theorem oct_mul_sub_l (a b c : Oct) :
    Oct.mul (Oct.sub a b) c = Oct.sub (Oct.mul a c) (Oct.mul b c) := by
  cases a; cases b; cases c; simp [Oct.mul, Oct.sub]; grind

private theorem oct_mul_sub_r (a b c : Oct) :
    Oct.mul a (Oct.sub b c) = Oct.sub (Oct.mul a b) (Oct.mul a c) := by
  cases a; cases b; cases c; simp [Oct.mul, Oct.sub]; grind

private theorem oct_mul_smul_l (k : Int) (a b : Oct) :
    Oct.mul (Oct.smul k a) b = Oct.smul k (Oct.mul a b) := by
  cases a; cases b; simp [Oct.mul, Oct.smul]; grind

private theorem oct_mul_smul_r (k : Int) (a b : Oct) :
    Oct.mul a (Oct.smul k b) = Oct.smul k (Oct.mul a b) := by
  cases a; cases b; simp [Oct.mul, Oct.smul]; grind

private theorem oct_mul_one_l (a : Oct) : Oct.mul Oct.one a = a := by
  cases a; simp [Oct.mul, Oct.one]

private theorem oct_mul_one_r (a : Oct) : Oct.mul a Oct.one = a := by
  cases a; simp [Oct.mul, Oct.one]

private theorem oct_conj_conj (a : Oct) : Oct.conj (Oct.conj a) = a := by
  cases a; simp [Oct.conj]

private theorem oct_sq_quad (z : Oct) :
    Oct.mul z z = Oct.sub (Oct.smul (2 * z.e0) z) (Oct.smul (Oct.normSq z) Oct.one) := by
  cases z; simp [Oct.mul, Oct.sub, Oct.smul, Oct.normSq, Oct.one]; grind

private theorem oct_conj_cancel_left (z x : Oct) :
    Oct.mul (Oct.conj z) (Oct.mul z x) = Oct.smul (Oct.normSq z) x := by
  cases z; cases x; simp [Oct.mul, Oct.conj, Oct.smul, Oct.normSq]; grind

private theorem oct_anticomm_imag (z w : Oct) (hw0 : w.e0 = 0)
    (hdot : (Oct.mul (Oct.conj z) w).e0 = 0) :
    Oct.add (Oct.mul z w) (Oct.mul w z) = Oct.smul (2 * z.e0) w := by
  cases z; cases w
  simp [Oct.mul, Oct.conj] at hw0 hdot
  simp [Oct.add, Oct.mul, Oct.smul]
  grind

private theorem oct_assoc_self_left (x y : Oct) : Oct.assoc x x y = Oct.zero := by
  unfold Oct.assoc
  rw [← oct_left_alternative]
  generalize Oct.mul x (Oct.mul x y) = a
  cases a; simp [Oct.sub, Oct.zero]

private theorem oct_assoc_self_right (x y : Oct) : Oct.assoc x y y = Oct.zero := by
  unfold Oct.assoc
  rw [oct_right_alternative]
  generalize Oct.mul x (Oct.mul y y) = a
  cases a; simp [Oct.sub, Oct.zero]

private theorem oct_assoc_self_flex (x y : Oct) : Oct.assoc x y x = Oct.zero := by
  unfold Oct.assoc
  rw [oct_flexible]
  generalize Oct.mul x (Oct.mul y x) = a
  cases a; simp [Oct.sub, Oct.zero]

private theorem oct_assoc_skew_12 (x y z : Oct) :
    Oct.assoc x y z = Oct.neg (Oct.assoc y x z) := by
  have h := oct_left_alternative (Oct.add x y) z
  simp only [oct_mul_add_l, oct_mul_add_r] at h
  rw [oct_left_alternative x z, oct_left_alternative y z] at h
  unfold Oct.assoc
  generalize Oct.mul (Oct.mul x x) z = p1 at h
  generalize Oct.mul (Oct.mul y y) z = p2 at h
  generalize Oct.mul x (Oct.mul y z) = a at h ⊢
  generalize Oct.mul y (Oct.mul x z) = b at h ⊢
  generalize Oct.mul (Oct.mul x y) z = c at h ⊢
  generalize Oct.mul (Oct.mul y x) z = d at h ⊢
  cases p1; cases p2; cases a; cases b; cases c; cases d
  simp [Oct.add, Oct.sub, Oct.neg] at h ⊢
  grind

private theorem oct_assoc_skew_23 (x y z : Oct) :
    Oct.assoc x y z = Oct.neg (Oct.assoc x z y) := by
  have h := oct_right_alternative x (Oct.add y z)
  simp only [oct_mul_add_l, oct_mul_add_r] at h
  rw [oct_right_alternative x y, oct_right_alternative x z] at h
  unfold Oct.assoc
  generalize Oct.mul x (Oct.mul y y) = p1 at h
  generalize Oct.mul x (Oct.mul z z) = p2 at h
  generalize Oct.mul (Oct.mul x y) z = a at h ⊢
  generalize Oct.mul (Oct.mul x z) y = b at h ⊢
  generalize Oct.mul x (Oct.mul y z) = c at h ⊢
  generalize Oct.mul x (Oct.mul z y) = d at h ⊢
  cases p1; cases p2; cases a; cases b; cases c; cases d
  simp [Oct.add, Oct.sub, Oct.neg] at h ⊢
  grind

private theorem oct_assoc_cyclic (x y z : Oct) : Oct.assoc x y z = Oct.assoc y z x := by
  rw [oct_assoc_skew_12 x y z, oct_assoc_skew_23 y x z]
  generalize Oct.assoc y z x = a
  cases a; simp [Oct.neg]

private theorem oct_assoc_skew_13 (x y z : Oct) : Oct.assoc x y z = Oct.neg (Oct.assoc z y x) := by
  rw [oct_assoc_skew_12 x y z, oct_assoc_skew_23 y x z, oct_assoc_skew_12 y z x]
  generalize Oct.assoc z y x = a
  cases a; simp [Oct.neg]

private theorem oct_assoc_sub_l (a b c d : Oct) :
    Oct.assoc (Oct.sub a b) c d = Oct.sub (Oct.assoc a c d) (Oct.assoc b c d) := by
  unfold Oct.assoc
  simp only [oct_mul_sub_l]
  generalize Oct.mul (Oct.mul a c) d = p1
  generalize Oct.mul (Oct.mul b c) d = p2
  generalize Oct.mul a (Oct.mul c d) = p3
  generalize Oct.mul b (Oct.mul c d) = p4
  cases p1; cases p2; cases p3; cases p4
  simp [Oct.sub]; grind

private theorem oct_assoc_sub_r (a b c d : Oct) :
    Oct.assoc a b (Oct.sub c d) = Oct.sub (Oct.assoc a b c) (Oct.assoc a b d) := by
  unfold Oct.assoc
  simp only [oct_mul_sub_r]
  generalize Oct.mul (Oct.mul a b) c = p1
  generalize Oct.mul (Oct.mul a b) d = p2
  generalize Oct.mul a (Oct.mul b c) = p3
  generalize Oct.mul a (Oct.mul b d) = p4
  cases p1; cases p2; cases p3; cases p4
  simp [Oct.sub]; grind

private theorem oct_assoc_smul_l (k : Int) (a b c : Oct) :
    Oct.assoc (Oct.smul k a) b c = Oct.smul k (Oct.assoc a b c) := by
  unfold Oct.assoc
  simp only [oct_mul_smul_l]
  generalize Oct.mul (Oct.mul a b) c = p1
  generalize Oct.mul a (Oct.mul b c) = p2
  cases p1; cases p2; simp [Oct.sub, Oct.smul]; grind

private theorem oct_assoc_smul_r (k : Int) (a b c : Oct) :
    Oct.assoc a b (Oct.smul k c) = Oct.smul k (Oct.assoc a b c) := by
  unfold Oct.assoc
  simp only [oct_mul_smul_r]
  generalize Oct.mul (Oct.mul a b) c = p1
  generalize Oct.mul a (Oct.mul b c) = p2
  cases p1; cases p2; simp [Oct.sub, Oct.smul]; grind

private theorem oct_assoc_one_l (b c : Oct) : Oct.assoc Oct.one b c = Oct.zero := by
  unfold Oct.assoc
  simp only [oct_mul_one_l]
  generalize Oct.mul b c = p
  cases p; simp [Oct.sub, Oct.zero]

private theorem oct_assoc_one_r (a b : Oct) : Oct.assoc a b Oct.one = Oct.zero := by
  unfold Oct.assoc
  simp only [oct_mul_one_r]
  generalize Oct.mul a b = p
  cases p; simp [Oct.sub, Oct.zero]

private theorem oct_teichmuller (w x y z : Oct) :
    Oct.add (Oct.sub (Oct.assoc (Oct.mul w x) y z) (Oct.assoc w (Oct.mul x y) z)) (Oct.assoc w x (Oct.mul y z)) =
    Oct.add (Oct.mul w (Oct.assoc x y z)) (Oct.mul (Oct.assoc w x y) z) := by
  unfold Oct.assoc
  simp only [oct_mul_sub_l, oct_mul_sub_r]
  generalize Oct.mul (Oct.mul (Oct.mul w x) y) z = t1
  generalize Oct.mul (Oct.mul w x) (Oct.mul y z) = t2
  generalize Oct.mul (Oct.mul w (Oct.mul x y)) z = t3
  generalize Oct.mul w (Oct.mul (Oct.mul x y) z) = t4
  generalize Oct.mul w (Oct.mul x (Oct.mul y z)) = t5
  cases t1; cases t2; cases t3; cases t4; cases t5
  simp [Oct.add, Oct.sub]; grind

private theorem oct_assoc_ortho_z (z x y : Oct) :
    Oct.add (Oct.mul z (Oct.assoc z x y)) (Oct.mul (Oct.assoc z x y) z) =
    Oct.smul (2 * z.e0) (Oct.assoc z x y) := by
  apply oct_anticomm_imag
  · simp only [Oct.assoc, Oct.sub]
    have h := oct_re_associative z x y
    omega
  · unfold Oct.assoc
    rw [oct_mul_sub_r]
    have h1 : (Oct.mul (Oct.conj z) (Oct.mul (Oct.mul z x) y)).e0 =
              (Oct.mul (Oct.mul (Oct.conj z) (Oct.mul z x)) y).e0 := (oct_re_associative _ _ _).symm
    have h2 : (Oct.mul (Oct.conj z) (Oct.mul z (Oct.mul x y))).e0 =
              (Oct.mul (Oct.mul (Oct.conj z) z) (Oct.mul x y)).e0 := (oct_re_associative _ _ _).symm
    have hsub : ∀ (a b : Oct), (Oct.sub a b).e0 = a.e0 - b.e0 := fun _ _ => rfl
    rw [hsub, h1, h2, oct_conj_cancel_left, (oct_mul_conj_self z).2, oct_mul_smul_l, oct_mul_smul_l, oct_mul_one_l]
    omega

/-- Fundamental right-factor lemma: `[z, x, y * z] = z * [z, x, y]`. -/
private theorem oct_assoc_pull_right (x y z : Oct) :
    Oct.assoc z x (Oct.mul y z) = Oct.mul z (Oct.assoc z x y) := by
  have hT := oct_teichmuller x y z z
  rw [oct_assoc_self_right (Oct.mul x y) z, oct_assoc_self_right y z,
      oct_sq_quad z, oct_assoc_sub_r, oct_assoc_smul_r, oct_assoc_smul_r, oct_assoc_one_r] at hT
  have hmul0 : ∀ (a : Oct), Oct.mul a Oct.zero = Oct.zero := by intro a; cases a; simp [Oct.mul, Oct.zero]
  rw [hmul0] at hT
  have hortho := oct_assoc_ortho_z z x y
  have hcyc : Oct.assoc x y z = Oct.assoc z x y := (oct_assoc_cyclic z x y).symm
  have hrot : Oct.assoc x (Oct.mul y z) z = Oct.assoc z x (Oct.mul y z) := (oct_assoc_cyclic z x (Oct.mul y z)).symm
  rw [hcyc, hrot] at hT
  generalize Oct.assoc z x (Oct.mul y z) = L at hT ⊢
  generalize Oct.mul z (Oct.assoc z x y) = A at hortho ⊢
  generalize Oct.mul (Oct.assoc z x y) z = B at hT hortho
  generalize Oct.smul (2 * z.e0) (Oct.assoc z x y) = C at hT hortho
  have hsc0 : Oct.smul (Oct.normSq z) Oct.zero = Oct.zero := by simp [Oct.smul, Oct.zero]
  rw [hsc0] at hT
  cases L; cases A; cases B; cases C
  simp [Oct.add, Oct.sub, Oct.zero] at hT hortho ⊢
  grind

/-- All three universal Moufang identities over `O(Z)`. -/
theorem oct_middle_moufang (x y z : Oct) :
    Oct.mul (Oct.mul z x) (Oct.mul y z) = Oct.mul z (Oct.mul (Oct.mul x y) z) := by
  have hp := oct_assoc_pull_right x y z
  have hcyc : Oct.assoc z x y = Oct.assoc x y z := oct_assoc_cyclic z x y
  rw [hcyc] at hp
  unfold Oct.assoc at hp
  rw [oct_mul_sub_r] at hp
  generalize Oct.mul (Oct.mul z x) (Oct.mul y z) = L at hp ⊢
  generalize Oct.mul z (Oct.mul (Oct.mul x y) z) = R at hp ⊢
  generalize Oct.mul z (Oct.mul x (Oct.mul y z)) = M at hp
  cases L; cases R; cases M
  simp [Oct.sub] at hp ⊢
  grind

theorem oct_left_moufang (x y z : Oct) :
    Oct.mul z (Oct.mul x (Oct.mul z y)) = Oct.mul (Oct.mul (Oct.mul z x) z) y := by
  have hT := oct_teichmuller z x z y
  rw [oct_assoc_self_flex z x] at hT
  have h0m : ∀ (a : Oct), Oct.mul Oct.zero a = Oct.zero := by intro a; cases a; simp [Oct.mul, Oct.zero]
  rw [h0m] at hT
  have hp := oct_assoc_pull_right y x z
  -- hp : [z, y, x*z] = z * [z, y, x]
  have h1 : Oct.assoc z (Oct.mul x z) y = Oct.neg (Oct.assoc z y (Oct.mul x z)) := oct_assoc_skew_23 z (Oct.mul x z) y
  have h2 : Oct.assoc x z y = Oct.assoc z y x := oct_assoc_cyclic x z y
  rw [h1, hp, h2] at hT
  -- Now hT simplifies to `[z*x, z, y] + [z, x, z*y] = 0`!
  generalize Oct.mul z (Oct.assoc z y x) = K at hT
  unfold Oct.assoc at hT
  generalize Oct.mul (Oct.mul (Oct.mul z x) z) y = R at hT ⊢
  generalize Oct.mul (Oct.mul z x) (Oct.mul z y) = M at hT
  generalize Oct.mul z (Oct.mul x (Oct.mul z y)) = L at hT ⊢
  cases L; cases R; cases M; cases K
  simp [Oct.add, Oct.sub, Oct.neg, Oct.zero] at hT ⊢
  grind

theorem oct_right_moufang (x y z : Oct) :
    Oct.mul (Oct.mul (Oct.mul x z) y) z = Oct.mul x (Oct.mul z (Oct.mul y z)) := by
  have hL := oct_left_moufang (Oct.conj y) (Oct.conj x) (Oct.conj z)
  have hc := congrArg Oct.conj hL
  simp only [oct_conj_mul, oct_conj_conj] at hc
  exact hc

/-- Explicit Sedenion zero-divisor collapse at dimension 16 (`QM-020`):
    `u = e1 + e10 ≠ 0`, `v = e3 + e14 ≠ 0`, yet `u * v = 0` and `N(u * v) = 0 ≠ 4 = N(u) * N(v)`. -/
def sedZeroDivU : Sed := ⟨Oct.basis 1, Oct.basis 2⟩
def sedZeroDivV : Sed := ⟨Oct.basis 3, Oct.basis 6⟩

theorem sedenion_zero_divisor_collapse :
    sedZeroDivU ≠ Sed.zero ∧
    sedZeroDivV ≠ Sed.zero ∧
    Sed.normSq sedZeroDivU = 2 ∧
    Sed.normSq sedZeroDivV = 2 ∧
    Sed.mul sedZeroDivU sedZeroDivV = Sed.zero ∧
    Sed.normSq (Sed.mul sedZeroDivU sedZeroDivV) ≠ Sed.normSq sedZeroDivU * Sed.normSq sedZeroDivV := by
  decide

/-- Nonzero integer rescalings `(c * u) * (d * v) = 0` of the explicit sedenion zero-divisor pair `(u, v)`. -/
theorem sedenion_infinite_zero_divisor_family (c d : Int) (hc : c ≠ 0) (hd : d ≠ 0) :
    let u : Sed := ⟨Oct.smul c (Oct.basis 1), Oct.smul c (Oct.basis 2)⟩
    let v : Sed := ⟨Oct.smul d (Oct.basis 3), Oct.smul d (Oct.basis 6)⟩
    u ≠ Sed.zero ∧ v ≠ Sed.zero ∧ Sed.mul u v = Sed.zero := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun s => s.lo.e1) h
    simp [Oct.smul, Oct.basis, Sed.zero, Oct.zero] at he
    exact hc he
  · intro h
    have he := congrArg (fun s => s.lo.e3) h
    simp [Oct.smul, Oct.basis, Sed.zero, Oct.zero] at he
    exact hd he
  · simp [Sed.mul, Sed.zero, Oct.smul, Oct.basis, Oct.mul, Oct.conj, Oct.add, Oct.sub, Oct.zero]
    grind

/-- Each of the 4 explicit basis vectors `Sed.annBasis k` lies in `ker(L_{e1 + e10})`. -/
theorem sedenion_annihilator_basis_zero (k : Fin 4) :
    Sed.mul sedZeroDivU (Sed.annBasis k) = Sed.zero := by
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ => change Sed.mul sedZeroDivU (Sed.annBasis ⟨0, by decide⟩) = Sed.zero; decide
  | 1, _ => change Sed.mul sedZeroDivU (Sed.annBasis ⟨1, by decide⟩) = Sed.zero; decide
  | 2, _ => change Sed.mul sedZeroDivU (Sed.annBasis ⟨2, by decide⟩) = Sed.zero; decide
  | 3, _ => change Sed.mul sedZeroDivU (Sed.annBasis ⟨3, by decide⟩) = Sed.zero; decide

/-- **Exact 4-Dimensional Sedenion Annihilator Subspace `ker(L_{e1 + e10}) ≅ Z^4` (`v1.3.0`):**
    A sedenion `v ∈ S(Z)` satisfies `(e1 + e10) * v = 0` IF AND ONLY IF there exists a UNIQUE
    4-tuple `c : Fin 4 → Int` such that `v = Sed.annLinComb c`, proving `ker(L_{e1+e10})` is a
    genuine rank-4 free `Z`-module (not merely scalar rescalings of a single pair). -/
theorem sedenion_annihilator_iff_unique_basis4 (v : Sed) :
    Sed.mul sedZeroDivU v = Sed.zero ↔
      (∃ c : Fin 4 → Int, v = Sed.annLinComb c ∧ ∀ c', v = Sed.annLinComb c' → c' = c) := by
  constructor
  · intro hv
    cases v with | mk a b =>
    cases a; cases b
    rename_i a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    refine ⟨fun k => match k.val with | 0 => b3 | 1 => b5 | 2 => b6 | _ => b7, ?_, ?_⟩
    · simp only [Sed.mul, sedZeroDivU, Sed.zero, Oct.basis, Oct.mul, Oct.conj, Oct.add, Oct.sub, Oct.zero,
                 Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero,
                 Sed.mk.injEq, Oct.mk.injEq] at hv
      simp only [Sed.annLinComb, Sed.annBasis, Sed.add, Sed.smul, Oct.add, Oct.smul, Oct.neg, Oct.basis,
                 Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero,
                 Sed.mk.injEq, Oct.mk.injEq]
      rcases hv with ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩⟩
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, trivial, by omega, trivial, trivial, trivial⟩⟩
    · intro c' hc'
      funext k
      rcases k with ⟨kv, hkv⟩
      match kv, hkv with
      | 0, _ =>
        have h := congrArg (fun s => s.hi.e3) hc'
        simp only [Sed.annLinComb, Sed.annBasis, Sed.add, Sed.smul, Oct.add, Oct.smul, Oct.neg, Oct.basis] at h
        change c' ⟨0, by decide⟩ = b3; omega
      | 1, _ =>
        have h := congrArg (fun s => s.hi.e5) hc'
        simp only [Sed.annLinComb, Sed.annBasis, Sed.add, Sed.smul, Oct.add, Oct.smul, Oct.neg, Oct.basis] at h
        change c' ⟨1, by decide⟩ = b5; omega
      | 2, _ =>
        have h := congrArg (fun s => s.hi.e6) hc'
        simp only [Sed.annLinComb, Sed.annBasis, Sed.add, Sed.smul, Oct.add, Oct.smul, Oct.neg, Oct.basis] at h
        change c' ⟨2, by decide⟩ = b6; omega
      | 3, _ =>
        have h := congrArg (fun s => s.hi.e7) hc'
        simp only [Sed.annLinComb, Sed.annBasis, Sed.add, Sed.smul, Oct.add, Oct.smul, Oct.neg, Oct.basis] at h
        change c' ⟨3, by decide⟩ = b7; omega
  · rintro ⟨c, rfl, _⟩
    simp only [Sed.mul, sedZeroDivU, Sed.annLinComb, Sed.annBasis, Sed.add, Sed.smul, Sed.zero,
               Oct.mul, Oct.conj, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.basis, Oct.zero,
               Sed.mk.injEq, Oct.mk.injEq]
    refine ⟨⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩,
            ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩⟩

end

end Octonionica.OctonionsSedenions
