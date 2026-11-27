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

/-- **Complete Rooted-Tree Connectivity of Positive Markov Triples (`v1.3.0`):**
    EVERY positive integer solution `(x, y, z)` to `x² + y² + z² = 3 x y z` is reachable from
    the unique root `(1, 1, 1)` by a finite sequence of coordinate swaps and Vieta involutions! -/
theorem markov_reaches_root_111 (x y z : Int)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : IsMarkov x y z) :
    MarkovReach x y z := by
  suffices h : ∀ (n : Nat) (a b c : Int), 0 < a → 0 < b → 0 < c →
      a + b + c = n → IsMarkov a b c → MarkovReach a b c by
    exact h (x + y + z).toNat x y z hx hy hz (by omega) hm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c ha hb hc hsum habc
    by_cases hall : a = b ∧ b = c
    · rcases hall with ⟨rfl, rfl⟩
      have ha1 : a = 1 := by
        unfold IsMarkov at habc
        have hpos : 0 < a * a := Int.mul_pos ha ha
        by_cases h1 : a = 1
        · exact h1
        · exfalso
          have hge2 : 2 ≤ a := by omega
          have hgt : 0 < (a * a) * (3 * a - 3) := Int.mul_pos hpos (by omega)
          have h0 : (a * a) * (3 * a - 3) = 0 := by grind
          omega
      subst ha1
      exact MarkovReach.root
    · by_cases hc_max : a ≤ c ∧ b ≤ c ∧ (a < c ∨ b < c)
      · have hac_lt : a < c := by
          by_cases hlt : a < c
          · exact hlt
          · have heq : a = c := by omega
            subst heq
            exact False.elim (markov_no_two_equal_max a b ha hb (by omega) (by unfold IsMarkov at habc ⊢; grind))
        have hbc_lt : b < c := by
          by_cases hlt : b < c
          · exact hlt
          · have heq : b = c := by omega
            subst heq
            exact False.elim (markov_no_two_equal_max b a hb ha (by omega) (by unfold IsMarkov at habc ⊢; grind))
        have hdesc : 0 < 3 * a * b - c ∧ 3 * a * b - c < c := by
          by_cases hle : a ≤ b
          · exact markov_strict_descent a b c ha hle hbc_lt habc
          · have hm' : IsMarkov b a c := by unfold IsMarkov at habc ⊢; grind
            have hd := markov_strict_descent b a c hb (by omega) hac_lt hm'
            grind
        have hm' := markov_vieta_preserves a b c habc
        have hprev := ih (a + b + (3 * a * b - c)).toNat (by omega) a b (3 * a * b - c) ha hb hdesc.1 (by omega) hm'
        have hback : 3 * a * b - (3 * a * b - c) = c := by omega
        simpa [hback] using MarkovReach.vieta hprev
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
          have hprev := ih (a + c + (3 * a * c - b)).toNat (by omega) a c (3 * a * c - b) ha hc hdesc.1 (by omega) hm'
          have hback : 3 * a * c - (3 * a * c - b) = b := by omega
          have hreach_acb : MarkovReach a c b := by simpa [hback] using MarkovReach.vieta hprev
          exact MarkovReach.swap23 hreach_acb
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
          have hprev := ih (b + c + (3 * b * c - a)).toNat (by omega) b c (3 * b * c - a) hb hc hdesc.1 (by omega) hm'
          have hback : 3 * b * c - (3 * b * c - a) = a := by omega
          have hreach_bca : MarkovReach b c a := by simpa [hback] using MarkovReach.vieta hprev
          exact MarkovReach.swap12 (MarkovReach.swap23 hreach_bca)

private theorem markovReach_pairwise_coprime {x y z : Int} (hreach : MarkovReach x y z) :
    (∀ d : Int, d ∣ x → d ∣ y → d = 1 ∨ d = -1) ∧
    (∀ d : Int, d ∣ y → d ∣ z → d = 1 ∨ d = -1) ∧
    (∀ d : Int, d ∣ x → d ∣ z → d = 1 ∨ d = -1) := by
  induction hreach with
  | root =>
    have h1 : ∀ d : Int, d ∣ (1 : Int) → d = 1 ∨ d = -1 := fun d ⟨k, hk⟩ => by
      by_cases hp : 0 ≤ d
      · have : d = 1 := by
          by_cases h0 : d = 0
          · simp [h0] at hk
          · by_cases h2 : 2 ≤ d
            · by_cases hk0 : k ≤ 0
              · have := Int.mul_nonpos_of_nonneg_of_nonpos hp hk0; omega
              · have := Int.mul_le_mul h2 (by omega : 1 ≤ k) (by omega) (by omega); omega
            · omega
        exact Or.inl this
      · have hnd : 1 ≤ -d := by omega
        have hnk : (-d) * (-k) = 1 := by grind
        have : -d = 1 := by
          by_cases h2 : 2 ≤ -d
          · by_cases hk0 : -k ≤ 0
            · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ -d) hk0; omega
            · have := Int.mul_le_mul h2 (by omega : 1 ≤ -k) (by omega) (by omega); omega
          · omega
        exact Or.inr (by omega)
    exact ⟨fun d hd _ => h1 d hd, fun d hd _ => h1 d hd, fun d hd _ => h1 d hd⟩
  | swap12 _ ih =>
    exact ⟨fun d h1 h2 => ih.1 d h2 h1, ih.2.2, ih.2.1⟩
  | swap23 _ ih =>
    exact ⟨ih.2.2, fun d h1 h2 => ih.2.1 d h2 h1, ih.1⟩
  | @vieta a b c _ ih =>
    refine ⟨ih.1, ?_, ?_⟩
    · intro d hdb hdv
      rcases hdb with ⟨kb, rfl⟩
      rcases hdv with ⟨kv, hkv⟩
      have hdc : d ∣ c := ⟨3 * a * kb - kv, by grind⟩
      exact ih.2.1 d ⟨kb, rfl⟩ hdc
    · intro d hda hdv
      rcases hda with ⟨ka, rfl⟩
      rcases hdv with ⟨kv, hkv⟩
      have hdc : d ∣ c := ⟨3 * ka * b - kv, by grind⟩
      exact ih.2.2 d ⟨ka, rfl⟩ hdc

/-- **Pairwise Coprimality of Every Positive Markov Triple (`v1.3.0`):**
    If `(x, y, z)` is a positive Markov triple, no integer `d > 1` divides any two of `x, y, z`. -/
theorem markov_pairwise_coprime (x y z : Int)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : IsMarkov x y z) :
    (∀ d : Int, d ∣ x → d ∣ y → d = 1 ∨ d = -1) ∧
    (∀ d : Int, d ∣ y → d ∣ z → d = 1 ∨ d = -1) ∧
    (∀ d : Int, d ∣ x → d ∣ z → d = 1 ∨ d = -1) :=
  markovReach_pairwise_coprime (markov_reaches_root_111 x y z hx hy hz hm)

/-- **Complete Classification of Singular Positive Markov Triples (`v1.3.0`):**
    The ONLY ordered positive Markov triples (`0 < x ≤ y ≤ z`) with a repeated entry
    are `(1, 1, 1)` and `(1, 1, 2)`! -/
theorem markov_singular_triples (x y z : Int)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hm : IsMarkov x y z) (hsing : x = y ∨ y = z) :
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 2) := by
  have hcop := markov_pairwise_coprime x y z hx (by omega) (by omega) hm
  rcases hsing with rfl | rfl
  · have hx1 : x = 1 := by
      rcases hcop.1 x ⟨1, by omega⟩ ⟨1, by omega⟩ with h | h <;> omega
    subst hx1
    unfold IsMarkov at hm
    have hfac : (z - 1) * (z - 2) = 0 := by grind
    rcases Int.mul_eq_zero.mp hfac with h1 | h2
    · left; omega
    · right; omega
  · have hy1 : y = 1 := by
      rcases hcop.2.1 y ⟨1, by omega⟩ ⟨1, by omega⟩ with h | h <;> omega
    omega

/-- **Exact Markoff Binary Quadratic Form Discriminant (`v1.3.0`):**
    For any Markov number `z` and integers `k, l` with `k² + 1 = l z`, the associated Markoff
    indefinite binary quadratic form `Q(u, v) = z u² + (3z - 2k) u v + (l - 3k) v²` has exact
    discriminant `9 z² - 4` and represents `z = Q(1, 0)`. -/
theorem markov_binary_form_discriminant (z k l : Int) (hk : k * k + 1 = l * z) :
    binQuadDisc z (3 * z - 2 * k) (l - 3 * k) = 9 * z * z - 4 ∧
    binQuadForm z (3 * z - 2 * k) (l - 3 * k) 1 0 = z := by
  unfold binQuadDisc binQuadForm
  exact ⟨by grind, by grind⟩

/-- **Exact Integer Hurwitz `√5` Norm Barrier for the Golden Ratio (`v1.3.0`):**
    For EVERY nonzero integer pair `(p, q) ∈ Z² \ {(0, 0)}`,
      `|(2 p - q)² - 5 q²| ≥ 4` (equivalently `|p² - p q - q²| ≥ 1`),
    establishing via elementary 2-adic infinite descent that `√5` is irrational and that the
    root Markoff form `Q_1(p, q) = p² - p q - q²` of discriminant `9·1² - 4 = 5` never vanishes! -/
theorem hurwitz_golden_norm_barrier (p q : Int) (hne : p ≠ 0 ∨ q ≠ 0) :
    4 ≤ Int.natAbs ((2 * p - q) * (2 * p - q) - 5 * q * q) := by
  have hnz : p * p - p * q - q * q ≠ 0 := by
    suffices hall : ∀ (n : Nat) (a b : Int), a.natAbs + b.natAbs = n →
        a * a - a * b - b * b = 0 → a = 0 ∧ b = 0 by
      intro h0
      have ⟨hp0, hq0⟩ := hall (p.natAbs + q.natAbs) p q rfl h0
      rcases hne with h | h <;> contradiction
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hsum h0
      by_cases hab : a = 0 ∧ b = 0
      · exact hab
      · exfalso
        have hmod : (a * a - a * b - b * b) % 2 = 0 := by omega
        have heven : a % 2 = 0 ∧ b % 2 = 0 := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with ha | ha <;> rcases hb2 with hb | hb
          · exact ⟨ha, hb⟩
          · have hq1 : a = 2 * (a / 2) := by omega
            have hq2 : b = 2 * (b / 2) + 1 := by omega
            have hodd : a * a - a * b - b * b = 2 * (2 * (a / 2) * (a / 2) - (a / 2) * (2 * (b / 2) + 1) - 2 * (b / 2) * (b / 2) - 2 * (b / 2) - 1) + 1 := by
              rw [hq1, hq2]; grind
            omega
          · have hq1 : a = 2 * (a / 2) + 1 := by omega
            have hq2 : b = 2 * (b / 2) := by omega
            have hodd : a * a - a * b - b * b = 2 * (2 * (a / 2) * (a / 2) + 2 * (a / 2) - (2 * (a / 2) + 1) * (b / 2) - 2 * (b / 2) * (b / 2)) + 1 := by
              rw [hq1, hq2]; grind
            omega
          · have hq1 : a = 2 * (a / 2) + 1 := by omega
            have hq2 : b = 2 * (b / 2) + 1 := by omega
            have hodd : a * a - a * b - b * b = 2 * (2 * (a / 2) * (a / 2) + 2 * (a / 2) - 2 * (a / 2) * (b / 2) - (a / 2) - (b / 2) - 2 * (b / 2) * (b / 2) - 2 * (b / 2) - 1) + 1 := by
              rw [hq1, hq2]; grind
            omega
        let a' := a / 2
        let b' := b / 2
        have ha' : a = 2 * a' := by omega
        have hb' : b = 2 * b' := by omega
        have h0' : a' * a' - a' * b' - b' * b' = 0 := by
          rw [ha', hb'] at h0; grind
        have hlt : a'.natAbs + b'.natAbs < n := by omega
        have ⟨ha0, hb0⟩ := ih (a'.natAbs + b'.natAbs) hlt a' b' rfl h0'
        omega
  have hid : (2 * p - q) * (2 * p - q) - 5 * q * q = 4 * (p * p - p * q - q * q) := by grind
  rw [hid]
  omega

end

end Octonionica.MarkovTree
