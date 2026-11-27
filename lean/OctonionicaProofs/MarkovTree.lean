module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec

/-!
# Pillar VI — The Markov Cubic Tree `x² + y² + z² = 3xyz`, Vieta Involution Completeness,
  Modular Obstructions, Infinite Fibonacci & Pell Branches, Quadratic-Residue Uniqueness
  Divisor Theorem, and Exact Integer Root-Gap Lower Bound (`NT-083`)
-/

namespace Octonionica.MarkovTree

open Octonionica.Spec

@[expose] public section

/-- Vieta mutation `(x, y, z) ↦ (x, y, 3xy - z)` preserves the Markov cubic identically and is involutive. -/
theorem markov_vieta_preserves (x y z : Int) (h : IsMarkov x y z) :
    IsMarkov x y (3 * x * y - z) := by
  unfold IsMarkov at h ⊢
  grind

theorem markov_vieta_involutive (x y z : Int) :
    3 * x * y - (3 * x * y - z) = z := by
  omega

/-- Strict Positive Descent Lemma: for any positive Markov triple with `0 < x ≤ y < z`,
    its Vieta partner `z' = 3xy - z` satisfies `0 < z' < z`! -/
theorem markov_strict_descent (x y z : Int)
    (hx : 0 < x) (hy : x ≤ y) (hz : y < z) (hm : IsMarkov x y z) :
    0 < 3 * x * y - z ∧ 3 * x * y - z < z := by
  unfold IsMarkov at hm
  have hprod : z * (3 * x * y - z) = x * x + y * y := by grind
  have hxy_pos : 0 < x * x + y * y := by
    have hx2 : 0 < x * x := Int.mul_pos hx hx
    have hy2 : 0 ≤ y * y := int_sq_nonneg y
    omega
  have hz_pos : 0 < z := by omega
  have hz'_pos : 0 < 3 * x * y - z := by
    by_cases hgt : 0 < 3 * x * y - z
    · exact hgt
    · have hle' : 0 ≤ -(3 * x * y - z) := by omega
      have hneg : 0 ≤ z * (-(3 * x * y - z)) := Int.mul_nonneg (by omega) hle'
      have hneg2 : z * (-(3 * x * y - z)) = -(z * (3 * x * y - z)) := by grind
      omega
  have hfac : (z - y) * ((3 * x * y - z) - y) = x * x + 2 * y * y - 3 * x * y * y := by grind
  have h3x : x * x + 2 * y * y - 3 * x * y * y ≤ 0 := by
    have h1 : x * x ≤ y * y := Int.mul_le_mul hy hy (by omega) (by omega)
    have h2 : 1 * (y * y) ≤ x * (y * y) := Int.mul_le_mul_of_nonneg_right hx (int_sq_nonneg y)
    have h2y : 2 * y * y = 2 * (y * y) := by grind
    have h4 : 3 * x * y * y = 3 * (x * (y * y)) := by grind
    omega
  have hzy_pos : 0 < z - y := by omega
  have hz'_le_y : 3 * x * y - z ≤ y := by
    by_cases hle : 3 * x * y - z ≤ y
    · exact hle
    · have hgt' : 0 < (3 * x * y - z) - y := by omega
      have hpos := Int.mul_pos hzy_pos hgt'
      omega
  exact ⟨hz'_pos, by omega⟩

private theorem markov_no_two_equal_max (a b : Int) (ha : 0 < a) (hb : 0 < b)
    (hlt : b < a) (hm : IsMarkov a a b) : False := by
  unfold IsMarkov at hm
  have heq : b * b = (3 * b - 2) * (a * a) := by grind
  have h3b : 1 ≤ 3 * b - 2 := by omega
  have hba : a * a ≤ b * b := by
    have := Int.mul_le_mul_of_nonneg_right h3b (int_sq_nonneg a)
    omega
  have h1 := Int.mul_lt_mul_of_pos_left hlt hb
  have h2 := Int.mul_lt_mul_of_pos_right hlt ha
  omega

/-- Exact `mod 3` Obstruction: NO positive Markov triple can contain a multiple of `3`! -/
theorem markov_no_multiple_of_three (x y z : Int)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : IsMarkov x y z) :
    x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧ z % 3 ≠ 0 := by
  suffices h : ∀ (N : Nat) (a b c : Int),
      0 < a → 0 < b → 0 < c → (a + b + c).toNat ≤ N → IsMarkov a b c →
      a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0 from
    h (x + y + z).toNat x y z hx hy hz (Nat.le_refl _) hm
  intro N
  induction N with
  | zero => intro a b c ha hb hc hsum _; omega
  | succ n ih =>
    intro a b c ha hb hc hsum habc
    have hsq3 : ∀ (t : Int),
        (t % 3 = 0 → (t * t) % 3 = 0) ∧
        (t % 3 = 1 → (t * t) % 3 = 1) ∧
        (t % 3 = 2 → (t * t) % 3 = 1) := by
      intro t
      refine ⟨?_, ?_, ?_⟩ <;> (intro ht; rw [Int.mul_emod, ht]; decide)
    have hmod3 : ∀ (u v w : Int), IsMarkov u v w → w % 3 = 0 → u % 3 = 0 ∧ v % 3 = 0 := by
      intro u v w h3 hw
      unfold IsMarkov at h3
      have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
      have hv : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
      have hw2 : (w * w) % 3 = 0 := (hsq3 w).1 hw
      have h3m : (3 * u * v * w) % 3 = 0 := by
        have : 3 * u * v * w = 3 * (u * v * w) := by grind
        rw [this]; omega
      rcases hu with hu0 | hu1 | hu2 <;> rcases hv with hv0 | hv1 | hv2
      · exact ⟨hu0, hv0⟩
      · have := (hsq3 u).1 hu0; have := (hsq3 v).2.1 hv1; omega
      · have := (hsq3 u).1 hu0; have := (hsq3 v).2.2 hv2; omega
      · have := (hsq3 u).2.1 hu1; have := (hsq3 v).1 hv0; omega
      · have := (hsq3 u).2.1 hu1; have := (hsq3 v).2.1 hv1; omega
      · have := (hsq3 u).2.1 hu1; have := (hsq3 v).2.2 hv2; omega
      · have := (hsq3 u).2.2 hu2; have := (hsq3 v).1 hv0; omega
      · have := (hsq3 u).2.2 hu2; have := (hsq3 v).2.1 hv1; omega
      · have := (hsq3 u).2.2 hu2; have := (hsq3 v).2.2 hv2; omega
    have hno_all3 : ¬ (a % 3 = 0 ∧ b % 3 = 0 ∧ c % 3 = 0) := by
      rintro ⟨ha3, hb3, hc3⟩
      by_cases hab : a = b ∧ b = c
      · rcases hab with ⟨rfl, rfl⟩
        unfold IsMarkov at habc
        have h1 : 3 * (a * a) = 3 * (a * a) * a := by grind
        have ha2 : 0 < a * a := Int.mul_pos ha ha
        have hge : 2 ≤ a := by omega
        have h2 : 3 * (a * a) * 2 ≤ 3 * (a * a) * a := Int.mul_le_mul_of_nonneg_left hge (by omega)
        omega
      · by_cases hc_max : a ≤ c ∧ b ≤ c ∧ (a < c ∨ b < c)
        · have hac : a < c := by
            by_cases hlt : a < c
            · exact hlt
            · have heq : a = c := by omega
              subst heq
              exact False.elim (markov_no_two_equal_max a b ha hb (by omega) (by unfold IsMarkov at habc ⊢; grind))
          have hbc : b < c := by
            by_cases hlt : b < c
            · exact hlt
            · have heq : b = c := by omega
              subst heq
              exact False.elim (markov_no_two_equal_max b a hb ha (by omega) (by unfold IsMarkov at habc ⊢; grind))
          have hdesc : 0 < 3 * a * b - c ∧ 3 * a * b - c < c := by
            by_cases hle : a ≤ b
            · exact markov_strict_descent a b c ha hle hbc habc
            · have hm' : IsMarkov b a c := by unfold IsMarkov at habc ⊢; grind
              have hd := markov_strict_descent b a c hb (by omega) hac hm'
              grind
          have hm' := markov_vieta_preserves a b c habc
          exact (ih a b (3 * a * b - c) ha hb hdesc.1 (by omega) hm').1 ha3
        · by_cases hb_max : a ≤ b ∧ c ≤ b ∧ (a < b ∨ c < b)
          · have hm_rot : IsMarkov a c b := by unfold IsMarkov at habc ⊢; grind
            have hab_lt : a < b := by
              by_cases hlt : a < b
              · exact hlt
              · have heq : a = b := by omega
                subst heq
                exact False.elim (markov_no_two_equal_max a c ha hc (by omega) (by unfold IsMarkov at habc ⊢; grind))
            have hcb_lt : c < b := by
              by_cases hlt : c < b
              · exact hlt
              · have heq : c = b := by omega
                subst heq
                exact False.elim (markov_no_two_equal_max c a hc ha (by omega) (by unfold IsMarkov at habc ⊢; grind))
            have hdesc : 0 < 3 * a * c - b ∧ 3 * a * c - b < b := by
              by_cases hle : a ≤ c
              · exact markov_strict_descent a c b ha hle hcb_lt hm_rot
              · have hm' : IsMarkov c a b := by unfold IsMarkov at hm_rot ⊢; grind
                have hd := markov_strict_descent c a b hc (by omega) hab_lt hm'
                grind
            have hm' := markov_vieta_preserves a c b hm_rot
            exact (ih a c (3 * a * c - b) ha hc hdesc.1 (by omega) hm').1 ha3
          · have ha_max : b ≤ a ∧ c ≤ a ∧ (b < a ∨ c < a) := by omega
            have hm_rot : IsMarkov b c a := by unfold IsMarkov at habc ⊢; grind
            have hba_lt : b < a := by
              by_cases hlt : b < a
              · exact hlt
              · have heq : b = a := by omega
                subst heq
                exact False.elim (markov_no_two_equal_max b c hb hc (by omega) (by unfold IsMarkov at habc ⊢; grind))
            have hca_lt : c < a := by
              by_cases hlt : c < a
              · exact hlt
              · have heq : c = a := by omega
                subst heq
                exact False.elim (markov_no_two_equal_max c b hc hb (by omega) (by unfold IsMarkov at habc ⊢; grind))
            have hdesc : 0 < 3 * b * c - a ∧ 3 * b * c - a < a := by
              by_cases hle : b ≤ c
              · exact markov_strict_descent b c a hb hle hca_lt hm_rot
              · have hm' : IsMarkov c b a := by unfold IsMarkov at hm_rot ⊢; grind
                have hd := markov_strict_descent c b a hc (by omega) hba_lt hm'
                grind
            have hm' := markov_vieta_preserves b c a hm_rot
            exact (ih b c (3 * b * c - a) hb hc hdesc.1 (by omega) hm').1 hb3
    refine ⟨?_, ?_, ?_⟩
    · intro ha3
      have hm1 : IsMarkov b c a := by unfold IsMarkov at habc ⊢; grind
      have ⟨hb3, hc3⟩ := hmod3 b c a hm1 ha3
      exact hno_all3 ⟨ha3, hb3, hc3⟩
    · intro hb3
      have hm1 : IsMarkov a c b := by unfold IsMarkov at habc ⊢; grind
      have ⟨ha3, hc3⟩ := hmod3 a c b hm1 hb3
      exact hno_all3 ⟨ha3, hb3, hc3⟩
    · intro hc3
      have ⟨ha3, hb3⟩ := hmod3 a b c habc hc3
      exact hno_all3 ⟨ha3, hb3, hc3⟩

/-- **Exact `mod 4` Classification & Obstruction for Positive Markov Triples:**
    By strong Vieta descent to `(1, 1, 1)`, EVERY positive Markov triple `(x, y, z)` has residues
    `(x % 4, y % 4, z % 4) ∈ {(1,1,1), (2,1,1), (1,2,1), (1,1,2)}`.
    In particular, NO positive Markov number is congruent to `0` or `3 (mod 4)`!
    (Positivity is essential: `(-1, -1, 1)` is a signed Markov triple with `-1 % 4 = 3`.) -/
theorem markov_positive_mod4_classification (x y z : Int)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : IsMarkov x y z) :
    (x % 4 = 1 ∧ y % 4 = 1 ∧ z % 4 = 1) ∨
    (x % 4 = 2 ∧ y % 4 = 1 ∧ z % 4 = 1) ∨
    (x % 4 = 1 ∧ y % 4 = 2 ∧ z % 4 = 1) ∨
    (x % 4 = 1 ∧ y % 4 = 1 ∧ z % 4 = 2) := by
  suffices h : ∀ (N : Nat) (a b c : Int),
      0 < a → 0 < b → 0 < c → (a + b + c).toNat ≤ N → IsMarkov a b c →
      (a % 4 = 1 ∧ b % 4 = 1 ∧ c % 4 = 1) ∨
      (a % 4 = 2 ∧ b % 4 = 1 ∧ c % 4 = 1) ∨
      (a % 4 = 1 ∧ b % 4 = 2 ∧ c % 4 = 1) ∨
      (a % 4 = 1 ∧ b % 4 = 1 ∧ c % 4 = 2) from
    h (x + y + z).toNat x y z hx hy hz (Nat.le_refl _) hm
  have hvieta_inv : ∀ (u v w : Int),
      ((u % 4 = 1 ∧ v % 4 = 1 ∧ (3 * u * v - w) % 4 = 1) ∨
       (u % 4 = 2 ∧ v % 4 = 1 ∧ (3 * u * v - w) % 4 = 1) ∨
       (u % 4 = 1 ∧ v % 4 = 2 ∧ (3 * u * v - w) % 4 = 1) ∨
       (u % 4 = 1 ∧ v % 4 = 1 ∧ (3 * u * v - w) % 4 = 2)) →
      (u % 4 = 1 ∧ v % 4 = 1 ∧ w % 4 = 1) ∨
      (u % 4 = 2 ∧ v % 4 = 1 ∧ w % 4 = 1) ∨
      (u % 4 = 1 ∧ v % 4 = 2 ∧ w % 4 = 1) ∨
      (u % 4 = 1 ∧ v % 4 = 1 ∧ w % 4 = 2) := by
    intro u v w hstep
    have h3uv : (3 * u * v - 3 * (u % 4) * (v % 4)) % 4 = 0 := by
      have hu : u = 4 * (u / 4) + u % 4 := by omega
      have hv : v = 4 * (v / 4) + v % 4 := by omega
      generalize u / 4 = qu, u % 4 = ru, v / 4 = qv, v % 4 = rv at hu hv ⊢
      subst hu; subst hv
      have : 3 * (4 * qu + ru) * (4 * qv + rv) - 3 * ru * rv =
             4 * (3 * (4 * qu * qv + qu * rv + ru * qv)) := by grind
      rw [this]; omega
    rcases hstep with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩
    · rw [hu, hv] at h3uv; right; right; right; refine ⟨hu, hv, by omega⟩
    · rw [hu, hv] at h3uv; right; left; refine ⟨hu, hv, by omega⟩
    · rw [hu, hv] at h3uv; right; right; left; refine ⟨hu, hv, by omega⟩
    · rw [hu, hv] at h3uv; left; refine ⟨hu, hv, by omega⟩
  intro N
  induction N with
  | zero => intro a b c ha hb hc hsum _; omega
  | succ n ih =>
    intro a b c ha hb hc hsum habc
    by_cases hab : a = b ∧ b = c
    · rcases hab with ⟨rfl, rfl⟩
      unfold IsMarkov at habc
      have h1 : 3 * (a * a) = 3 * (a * a) * a := by grind
      have ha2 : 0 < a * a := Int.mul_pos ha ha
      have ha1 : a = 1 := by
        by_cases hle : a ≤ 1
        · omega
        · have hge : 2 ≤ a := by omega
          have h2 : 3 * (a * a) * 2 ≤ 3 * (a * a) * a := Int.mul_le_mul_of_nonneg_left hge (by omega)
          omega
      subst ha1; left; omega
    · by_cases hc_max : a ≤ c ∧ b ≤ c ∧ (a < c ∨ b < c)
      · have hac : a < c := by
          by_cases hlt : a < c
          · exact hlt
          · have heq : a = c := by omega
            subst heq
            exact False.elim (markov_no_two_equal_max a b ha hb (by omega) (by unfold IsMarkov at habc ⊢; grind))
        have hbc : b < c := by
          by_cases hlt : b < c
          · exact hlt
          · have heq : b = c := by omega
            subst heq
            exact False.elim (markov_no_two_equal_max b a hb ha (by omega) (by unfold IsMarkov at habc ⊢; grind))
        have hdesc : 0 < 3 * a * b - c ∧ 3 * a * b - c < c := by
          by_cases hle : a ≤ b
          · exact markov_strict_descent a b c ha hle hbc habc
          · have hm' : IsMarkov b a c := by unfold IsMarkov at habc ⊢; grind
            have hd := markov_strict_descent b a c hb (by omega) hac hm'
            grind
        have hm' := markov_vieta_preserves a b c habc
        exact hvieta_inv a b c (ih a b (3 * a * b - c) ha hb hdesc.1 (by omega) hm')
      · by_cases hb_max : a ≤ b ∧ c ≤ b ∧ (a < b ∨ c < b)
        · have hm_rot : IsMarkov a c b := by unfold IsMarkov at habc ⊢; grind
          have hab_lt : a < b := by
            by_cases hlt : a < b
            · exact hlt
            · have heq : a = b := by omega
              subst heq
              exact False.elim (markov_no_two_equal_max a c ha hc (by omega) (by unfold IsMarkov at habc ⊢; grind))
          have hcb_lt : c < b := by
            by_cases hlt : c < b
            · exact hlt
            · have heq : c = b := by omega
              subst heq
              exact False.elim (markov_no_two_equal_max c a hc ha (by omega) (by unfold IsMarkov at habc ⊢; grind))
          have hdesc : 0 < 3 * a * c - b ∧ 3 * a * c - b < b := by
            by_cases hle : a ≤ c
            · exact markov_strict_descent a c b ha hle hcb_lt hm_rot
            · have hm' : IsMarkov c a b := by unfold IsMarkov at hm_rot ⊢; grind
              have hd := markov_strict_descent c a b hc (by omega) hab_lt hm'
              grind
          have hm' := markov_vieta_preserves a c b hm_rot
          have hres := hvieta_inv a c b (ih a c (3 * a * c - b) ha hc hdesc.1 (by omega) hm')
          rcases hres with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · left; exact ⟨h1, h3, h2⟩
          · right; left; exact ⟨h1, h3, h2⟩
          · right; right; right; exact ⟨h1, h3, h2⟩
          · right; right; left; exact ⟨h1, h3, h2⟩
        · have ha_max : b ≤ a ∧ c ≤ a ∧ (b < a ∨ c < a) := by omega
          have hm_rot : IsMarkov b c a := by unfold IsMarkov at habc ⊢; grind
          have hba_lt : b < a := by
            by_cases hlt : b < a
            · exact hlt
            · have heq : b = a := by omega
              subst heq
              exact False.elim (markov_no_two_equal_max b c hb hc (by omega) (by unfold IsMarkov at habc ⊢; grind))
          have hca_lt : c < a := by
            by_cases hlt : c < a
            · exact hlt
            · have heq : c = a := by omega
              subst heq
              exact False.elim (markov_no_two_equal_max c b hc hb (by omega) (by unfold IsMarkov at habc ⊢; grind))
          have hdesc : 0 < 3 * b * c - a ∧ 3 * b * c - a < a := by
            by_cases hle : b ≤ c
            · exact markov_strict_descent b c a hb hle hca_lt hm_rot
            · have hm' : IsMarkov c b a := by unfold IsMarkov at hm_rot ⊢; grind
              have hd := markov_strict_descent c b a hc (by omega) hba_lt hm'
              grind
          have hm' := markov_vieta_preserves b c a hm_rot
          have hres := hvieta_inv b c a (ih b c (3 * b * c - a) hb hc hdesc.1 (by omega) hm')
          rcases hres with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · left; exact ⟨h3, h1, h2⟩
          · right; right; left; exact ⟨h3, h1, h2⟩
          · right; right; right; exact ⟨h3, h1, h2⟩
          · right; left; exact ⟨h3, h1, h2⟩

/-- Exact `mod 4` Obstruction Corollary: NO positive Markov triple can contain `m ≡ 3 (mod 4)`. -/
theorem markov_no_three_mod_four (x y z : Int)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : IsMarkov x y z) :
    x % 4 ≠ 3 ∧ y % 4 ≠ 3 ∧ z % 4 ≠ 3 := by
  rcases markov_positive_mod4_classification x y z hx hy hz hm with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Universal Infinite Fibonacci Branch of the Markov Tree: `(1, F_{2k+1}, F_{2k+3})` for ALL `k ∈ N`! -/
theorem markov_fibonacci_branch (k : Nat) :
    IsMarkov 1 (fibNat (2 * k + 1)) (fibNat (2 * k + 3)) := by
  have hstep : ∀ n, fibNat (n + 4) = 3 * fibNat (n + 2) - fibNat n := by
    intro n
    simp only [fibNat]
    omega
  induction k with
  | zero => unfold IsMarkov; decide
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have h2 : 2 * (m + 1) + 3 = (2 * m + 1) + 4 := by omega
    rw [h1, h2, hstep (2 * m + 1)]
    have hv := markov_vieta_preserves 1 (fibNat (2 * m + 3)) (fibNat (2 * m + 1))
      (by unfold IsMarkov at ih ⊢; grind)
    have heq : 3 * 1 * fibNat (2 * m + 3) - fibNat (2 * m + 1) = 3 * fibNat (2 * m + 1 + 2) - fibNat (2 * m + 1) := by
      have : 2 * m + 1 + 2 = 2 * m + 3 := by omega
      rw [this]; omega
    rw [heq] at hv
    exact hv

/-- Universal Infinite Pell Branch of the Markov Tree: `(2, P_{2k+1}, P_{2k+3})` for ALL `k ∈ N`! -/
theorem markov_pell_branch (k : Nat) :
    IsMarkov 2 (pellNat (2 * k + 1)) (pellNat (2 * k + 3)) := by
  have hstep : ∀ n, pellNat (n + 4) = 6 * pellNat (n + 2) - pellNat n := by
    intro n
    simp only [pellNat]
    omega
  induction k with
  | zero => unfold IsMarkov; decide
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have h2 : 2 * (m + 1) + 3 = (2 * m + 1) + 4 := by omega
    rw [h1, h2, hstep (2 * m + 1)]
    have hv := markov_vieta_preserves 2 (pellNat (2 * m + 3)) (pellNat (2 * m + 1))
      (by unfold IsMarkov at ih ⊢; grind)
    have heq : 3 * 2 * pellNat (2 * m + 3) - pellNat (2 * m + 1) = 6 * pellNat (2 * m + 1 + 2) - pellNat (2 * m + 1) := by
      have : 2 * m + 1 + 2 = 2 * m + 3 := by omega
      rw [this]; omega
    rw [heq] at hv
    exact hv

/-- **Quadratic-Residue Uniqueness Divisor Obstruction (`NT-083`):**
    If two Markov triples `(x1, y1, z)` and `(x2, y2, z)` share the same element `z`, then
    `z ∣ (x1 * y2 - x2 * y1) * (x1 * y2 + x2 * y1)`! -/
theorem markov_uniqueness_divisor_obstruction (x1 y1 x2 y2 z : Int)
    (h1 : IsMarkov x1 y1 z) (h2 : IsMarkov x2 y2 z) :
    ∃ q : Int, (x1 * y2 - x2 * y1) * (x1 * y2 + x2 * y1) = z * q := by
  unfold IsMarkov at h1 h2
  refine ⟨(3 * x1 * y1 - z) * y2 * y2 - (3 * x2 * y2 - z) * y1 * y1, ?_⟩
  grind

/-- Elementary integer inequality `0 < 9 m² - 4 < 9 m²` for all `m ≥ 1`
    (no Markov hypothesis, `√5`, or Lagrange spectrum is formalized here; retained for compatibility). -/
theorem markov_hurwitz_lagrange_barrier (m : Int) (hm : 1 ≤ m) :
    0 < 9 * m * m - 4 ∧ 9 * m * m - 4 < 9 * m * m := by
  have hm2 : 1 ≤ m * m := Int.mul_le_mul hm hm (by omega) (by omega)
  have h9 : 9 * m * m = 9 * (m * m) := by grind
  omega

end

end Octonionica.MarkovTree
