module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec
public import OctonionicaProofs.OctonionsSedenions

/-!
# Pillar III — 27-Dimensional Exceptional Albert Jordan Algebra `J_3(O(Z))`,
  Freudenthal Adjoint, Cubic Cayley-Hamilton, Universal Jordan Identity & Peirce Primitivity (`QM-020`)
-/

namespace Octonionica.AlbertJordan

open Octonionica.Spec
open Octonionica.OctonionsSedenions

@[expose] public section

-- Helper octonion identities for fast compositional Albert proofs
private theorem oct_mul_e0_comm (x y : Oct) : (Oct.mul x y).e0 = (Oct.mul y x).e0 := by
  cases x; cases y; simp [Oct.mul]; grind

private theorem oct_mul_conj_e0_comm (x y : Oct) :
    (Oct.mul x (Oct.conj y)).e0 = (Oct.mul (Oct.conj x) y).e0 := by
  cases x; cases y; simp [Oct.mul, Oct.conj]; grind

private theorem oct_add_comm (x y : Oct) : Oct.add x y = Oct.add y x := by
  cases x; cases y; simp [Oct.add]; grind

private theorem oct_mul_conj_cancel_left (x y : Oct) :
    Oct.mul x (Oct.mul (Oct.conj x) y) = Oct.smul (Oct.normSq x) y := by
  cases x; cases y; simp [Oct.mul, Oct.conj, Oct.smul, Oct.normSq]; grind

private theorem oct_mul_conj_cancel_right (x y : Oct) :
    Oct.mul (Oct.mul x (Oct.conj y)) y = Oct.smul (Oct.normSq y) x := by
  cases x; cases y; simp [Oct.mul, Oct.conj, Oct.smul, Oct.normSq]; grind

private theorem oct_triple_re_cyclic (x y z : Oct) :
    (Oct.mul x (Oct.mul y z)).e0 = (Oct.mul y (Oct.mul z x)).e0 := by
  cases x; cases y; cases z; simp [Oct.mul]; grind

private theorem oct_triple_re_conj (x y z : Oct) :
    (Oct.mul (Oct.conj x) (Oct.mul (Oct.conj z) (Oct.conj y))).e0 = (Oct.mul (Oct.mul x y) z).e0 := by
  cases x; cases y; cases z; simp [Oct.mul, Oct.conj]; grind

/-- Commutativity of the 27D Albert Jordan product: `X ∘₂ Y = Y ∘₂ X`. -/
theorem albert_mul2_comm (X Y : Albert) : Albert.mul2 X Y = Albert.mul2 Y X := by
  have h1 : (Oct.mul X.u3 (Oct.conj Y.u3)).e0 = (Oct.mul Y.u3 (Oct.conj X.u3)).e0 := by
    rw [oct_mul_e0_comm, oct_mul_conj_e0_comm]
  have h2 : (Oct.mul (Oct.conj X.u2) Y.u2).e0 = (Oct.mul (Oct.conj Y.u2) X.u2).e0 := by
    rw [oct_mul_e0_comm, ← oct_mul_conj_e0_comm]
  have h3 : (Oct.mul (Oct.conj X.u3) Y.u3).e0 = (Oct.mul (Oct.conj Y.u3) X.u3).e0 := by
    rw [oct_mul_e0_comm, ← oct_mul_conj_e0_comm]
  have h4 : (Oct.mul X.u1 (Oct.conj Y.u1)).e0 = (Oct.mul Y.u1 (Oct.conj X.u1)).e0 := by
    rw [oct_mul_e0_comm, oct_mul_conj_e0_comm]
  have h5 : (Oct.mul X.u2 (Oct.conj Y.u2)).e0 = (Oct.mul Y.u2 (Oct.conj X.u2)).e0 := by
    rw [oct_mul_e0_comm, oct_mul_conj_e0_comm]
  have h6 : (Oct.mul (Oct.conj X.u1) Y.u1).e0 = (Oct.mul (Oct.conj Y.u1) X.u1).e0 := by
    rw [oct_mul_e0_comm, ← oct_mul_conj_e0_comm]
  simp only [Albert.mul2]
  congr 1
  · rw [h1, h2]; grind
  · rw [h3, h4]; grind
  · rw [h5, h6]; grind
  · rw [oct_add_comm (Oct.smul (X.a2 + X.a3) Y.u1), oct_add_comm (Oct.mul (Oct.conj X.u3) (Oct.conj Y.u2))]
  · rw [oct_add_comm (Oct.smul (X.a3 + X.a1) Y.u2), oct_add_comm (Oct.mul (Oct.conj X.u1) (Oct.conj Y.u3))]
  · rw [oct_add_comm (Oct.smul (X.a1 + X.a2) Y.u3), oct_add_comm (Oct.mul (Oct.conj X.u2) (Oct.conj Y.u1))]

/-- Bilinearity helpers for `Albert.mul2`. -/
theorem albert_mul2_add_right (X Y Z : Albert) :
    Albert.mul2 X (Albert.add Y Z) = Albert.add (Albert.mul2 X Y) (Albert.mul2 X Z) := by
  cases X with | mk xa1 xa2 xa3 xu1 xu2 xu3 =>
  cases Y with | mk ya1 ya2 ya3 yu1 yu2 yu3 =>
  cases Z with | mk za1 za2 za3 zu1 zu2 zu3 =>
  have hconj_add : ∀ (b c : Oct), Oct.conj (Oct.add b c) = Oct.add (Oct.conj b) (Oct.conj c) := by
    intro b c; cases b; cases c; simp [Oct.conj, Oct.add]; grind
  have hmul_add_r : ∀ (a b c : Oct), Oct.mul a (Oct.add b c) = Oct.add (Oct.mul a b) (Oct.mul a c) := by
    intro a b c; cases a; cases b; cases c; simp [Oct.mul, Oct.add]; grind
  have hmul_add_l : ∀ (a b c : Oct), Oct.mul (Oct.add a b) c = Oct.add (Oct.mul a c) (Oct.mul b c) := by
    intro a b c; cases a; cases b; cases c; simp [Oct.mul, Oct.add]; grind
  have hsmul_add : ∀ (k : Int) (b c : Oct), Oct.smul k (Oct.add b c) = Oct.add (Oct.smul k b) (Oct.smul k c) := by
    intro k b c; cases b; cases c; simp [Oct.smul, Oct.add]; grind
  have hadd_smul : ∀ (k1 k2 : Int) (a : Oct), Oct.smul (k1 + k2) a = Oct.add (Oct.smul k1 a) (Oct.smul k2 a) := by
    intro k1 k2 a; cases a; simp [Oct.smul, Oct.add]; grind
  have h_rearr : ∀ (p q r s t u v w : Oct),
      Oct.add (Oct.add (Oct.add p q) (Oct.add r s)) (Oct.add (Oct.add t u) (Oct.add v w)) =
      Oct.add (Oct.add (Oct.add p r) (Oct.add t v)) (Oct.add (Oct.add q s) (Oct.add u w)) := by
    intro p q r s t u v w
    cases p; cases q; cases r; cases s; cases t; cases u; cases v; cases w
    simp [Oct.add]; grind
  have hadd_e0 : ∀ (a b : Oct), (Oct.add a b).e0 = a.e0 + b.e0 := fun _ _ => rfl
  simp only [Albert.mul2, Albert.add, hconj_add, hmul_add_r, hmul_add_l, hsmul_add, hadd_e0]
  congr 1
  · grind
  · grind
  · grind
  · have hs : ya2 + za2 + (ya3 + za3) = (ya2 + ya3) + (za2 + za3) := by omega
    rw [hs, hadd_smul (ya2 + ya3) (za2 + za3) xu1]; exact h_rearr _ _ _ _ _ _ _ _
  · have hs : ya3 + za3 + (ya1 + za1) = (ya3 + ya1) + (za3 + za1) := by omega
    rw [hs, hadd_smul (ya3 + ya1) (za3 + za1) xu2]; exact h_rearr _ _ _ _ _ _ _ _
  · have hs : ya1 + za1 + (ya2 + za2) = (ya1 + ya2) + (za1 + za2) := by omega
    rw [hs, hadd_smul (ya1 + ya2) (za1 + za2) xu3]; exact h_rearr _ _ _ _ _ _ _ _

theorem albert_mul2_smul_right (c : Int) (X Y : Albert) :
    Albert.mul2 X (Albert.smul c Y) = Albert.smul c (Albert.mul2 X Y) := by
  have hconj_sc : ∀ (b : Oct), Oct.conj (Oct.smul c b) = Oct.smul c (Oct.conj b) := by
    intro b; cases b; simp [Oct.conj, Oct.smul]; grind
  have hmul_sc_r : ∀ (a b : Oct), Oct.mul a (Oct.smul c b) = Oct.smul c (Oct.mul a b) := by
    intro a b; cases a; cases b; simp [Oct.mul, Oct.smul]; grind
  have hmul_sc_l : ∀ (a b : Oct), Oct.mul (Oct.smul c a) b = Oct.smul c (Oct.mul a b) := by
    intro a b; cases a; cases b; simp [Oct.mul, Oct.smul]; grind
  have hsc_e0 : ∀ (a : Oct), (Oct.smul c a).e0 = c * a.e0 := fun _ => rfl
  have hsc_add : ∀ (a b : Oct), Oct.smul c (Oct.add a b) = Oct.add (Oct.smul c a) (Oct.smul c b) := by
    intro a b; cases a; cases b; simp [Oct.smul, Oct.add]; grind
  have hsc_sc : ∀ (k : Int) (a : Oct), Oct.smul k (Oct.smul c a) = Oct.smul c (Oct.smul k a) := by
    intro k a; cases a; simp [Oct.smul]; grind
  have hsc_dist : ∀ (k1 k2 : Int) (a : Oct), Oct.smul (c * k1 + c * k2) a = Oct.smul c (Oct.smul (k1 + k2) a) := by
    intro k1 k2 a; cases a; simp [Oct.smul]; grind
  simp only [Albert.mul2, Albert.smul, hconj_sc, hmul_sc_r, hmul_sc_l, hsc_e0, hsc_add, hsc_sc, hsc_dist]
  congr 1 <;> grind

theorem albert_mul2_id_right (X : Albert) :
    Albert.mul2 X Albert.id = Albert.smul 2 X := by
  have hz_r : ∀ (a : Oct), Oct.mul a Oct.zero = Oct.zero := by intro a; cases a; simp [Oct.mul, Oct.zero]
  have hz_l : ∀ (a : Oct), Oct.mul Oct.zero a = Oct.zero := by intro a; cases a; simp [Oct.mul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have haz : ∀ (a : Oct), Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hza : ∀ (a : Oct), Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hze0 : Oct.zero.e0 = 0 := rfl
  simp only [Albert.mul2, Albert.id, Albert.smul, hcz, hz_r, hz_l, hsc0, haz, hza, hze0]
  congr 1 <;> grind

/-- Exact algebraic relation between Freudenthal adjoint and Jordan square:
    `2 * X# = (X ∘₂ X) - 2 Tr(X) X + 2 S(X) I₃` across all 27 components. -/
theorem albert_two_adjoint_eq_quad (X : Albert) :
    Albert.smul 2 (Albert.adjoint X) =
      Albert.add (Albert.mul2 X X)
        (Albert.add (Albert.smul (-2 * Albert.trace X) X)
                    (Albert.smul (2 * Albert.quadFormS X) Albert.id)) := by
  have hn1 : (Oct.mul X.u1 (Oct.conj X.u1)).e0 = Oct.normSq X.u1 := by
    cases X.u1; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn1' : (Oct.mul (Oct.conj X.u1) X.u1).e0 = Oct.normSq X.u1 := by
    cases X.u1; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn2 : (Oct.mul X.u2 (Oct.conj X.u2)).e0 = Oct.normSq X.u2 := by
    cases X.u2; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn2' : (Oct.mul (Oct.conj X.u2) X.u2).e0 = Oct.normSq X.u2 := by
    cases X.u2; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn3 : (Oct.mul X.u3 (Oct.conj X.u3)).e0 = Oct.normSq X.u3 := by
    cases X.u3; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn3' : (Oct.mul (Oct.conj X.u3) X.u3).e0 = Oct.normSq X.u3 := by
    cases X.u3; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hoff : ∀ (a1 a2 a3 s : Int) (u v : Oct),
      Oct.smul 2 (Oct.sub v (Oct.smul a1 u)) =
      Oct.add (Oct.add (Oct.add (Oct.smul (a2 + a3) u) (Oct.smul (a2 + a3) u)) (Oct.add v v))
              (Oct.add (Oct.smul (-2 * (a1 + a2 + a3)) u) (Oct.smul (2 * s) Oct.zero)) := by
    intro a1 a2 a3 s u v
    cases u; cases v; simp [Oct.smul, Oct.sub, Oct.add, Oct.zero]; grind
  simp only [Albert.adjoint, Albert.mul2, Albert.add, Albert.smul, Albert.trace, Albert.quadFormS, Albert.id,
             hn1, hn1', hn2, hn2', hn3, hn3']
  congr 1
  · grind
  · grind
  · grind
  · exact hoff X.a1 X.a2 X.a3 _ X.u1 (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2))
  · have htr : X.a1 + X.a2 + X.a3 = X.a2 + X.a3 + X.a1 := by omega
    rw [htr]; exact hoff X.a2 X.a3 X.a1 _ X.u2 (Oct.mul (Oct.conj X.u1) (Oct.conj X.u3))
  · have htr : X.a1 + X.a2 + X.a3 = X.a3 + X.a1 + X.a2 := by omega
    rw [htr]; exact hoff X.a3 X.a1 X.a2 _ X.u3 (Oct.mul (Oct.conj X.u2) (Oct.conj X.u1))

/-- Key octonion off-diagonal cancellation lemma for Freudenthal adjoint:
    `conj(u3) * conj(u1 * u3) + conj(u2 * u1) * conj(u2)` cancels `normSq` terms identically! -/
private theorem oct_freudenthal_offdiag_cancel (a1 a2 a3 : Int) (u1 u2 u3 : Oct) :
    Oct.add
      (Oct.add (Oct.smul (a2 + a3) (Oct.sub (Oct.mul (Oct.conj u3) (Oct.conj u2)) (Oct.smul a1 u1)))
               (Oct.smul ((a3 * a1 - Oct.normSq u2) + (a1 * a2 - Oct.normSq u3)) u1))
      (Oct.add (Oct.mul (Oct.conj u3) (Oct.conj (Oct.sub (Oct.mul (Oct.conj u1) (Oct.conj u3)) (Oct.smul a2 u2))))
               (Oct.mul (Oct.conj (Oct.sub (Oct.mul (Oct.conj u2) (Oct.conj u1)) (Oct.smul a3 u3))) (Oct.conj u2)))
    = Oct.zero := by
  have hsub_conj : ∀ (p q : Oct), Oct.conj (Oct.sub p q) = Oct.sub (Oct.conj p) (Oct.conj q) := by
    intro p q; cases p; cases q; simp [Oct.conj, Oct.sub]; grind
  have hcc : ∀ (p : Oct), Oct.conj (Oct.conj p) = p := by
    intro p; cases p; simp [Oct.conj]
  have hmul_sub_r : ∀ (p q r : Oct), Oct.mul p (Oct.sub q r) = Oct.sub (Oct.mul p q) (Oct.mul p r) := by
    intro p q r; cases p; cases q; cases r; simp [Oct.mul, Oct.sub]; grind
  have hmul_sub_l : ∀ (p q r : Oct), Oct.mul (Oct.sub p q) r = Oct.sub (Oct.mul p r) (Oct.mul q r) := by
    intro p q r; cases p; cases q; cases r; simp [Oct.mul, Oct.sub]; grind
  have hconj_sc : ∀ (k : Int) (p : Oct), Oct.conj (Oct.smul k p) = Oct.smul k (Oct.conj p) := by
    intro k p; cases p; simp [Oct.conj, Oct.smul]; grind
  have hmul_sc_r : ∀ (k : Int) (p q : Oct), Oct.mul p (Oct.smul k q) = Oct.smul k (Oct.mul p q) := by
    intro k p q; cases p; cases q; simp [Oct.mul, Oct.smul]; grind
  have hmul_sc_l : ∀ (k : Int) (p q : Oct), Oct.mul (Oct.smul k p) q = Oct.smul k (Oct.mul p q) := by
    intro k p q; cases p; cases q; simp [Oct.mul, Oct.smul]; grind
  simp only [hsub_conj, oct_conj_mul, hcc, hconj_sc, hmul_sub_r, hmul_sub_l, hmul_sc_r, hmul_sc_l]
  have hcL : Oct.mul (Oct.conj u3) (Oct.mul u3 u1) = Oct.smul (Oct.normSq u3) u1 := by
    have h := oct_mul_conj_cancel_left (Oct.conj u3) u1
    rw [hcc] at h
    have hn : Oct.normSq (Oct.conj u3) = Oct.normSq u3 := by cases u3; simp [Oct.normSq, Oct.conj]; grind
    rw [hn] at h; exact h
  have hcR : Oct.mul (Oct.mul u1 u2) (Oct.conj u2) = Oct.smul (Oct.normSq u2) u1 := by
    have h := oct_mul_conj_cancel_right u1 (Oct.conj u2)
    rw [hcc] at h
    have hn : Oct.normSq (Oct.conj u2) = Oct.normSq u2 := by cases u2; simp [Oct.normSq, Oct.conj]; grind
    rw [hn] at h; exact h
  rw [hcL, hcR]
  generalize Oct.mul (Oct.conj u3) (Oct.conj u2) = P
  cases u1; cases P
  simp [Oct.add, Oct.sub, Oct.smul, Oct.zero]
  grind

/-- **Freudenthal Cubic Adjoint Identity (`J_3(O)`):** `X ∘₂ X# = 2 det(X) I₃` across ALL 27 components! -/
theorem albert_freudenthal_adjoint_identity (X : Albert) :
    Albert.mul2 X (Albert.adjoint X) = Albert.smul (2 * Albert.det X) Albert.id := by
  have hsub_conj : ∀ (p q : Oct), Oct.conj (Oct.sub p q) = Oct.sub (Oct.conj p) (Oct.conj q) := by
    intro p q; cases p; cases q; simp [Oct.conj, Oct.sub]; grind
  have hcc : ∀ (p : Oct), Oct.conj (Oct.conj p) = p := by intro p; cases p; simp [Oct.conj]
  have hmul_sub_e0 : ∀ (p q r : Oct), (Oct.mul p (Oct.sub q r)).e0 = (Oct.mul p q).e0 - (Oct.mul p r).e0 := by
    intro p q r; cases p; cases q; cases r; simp [Oct.mul, Oct.sub]; grind
  have hconj_sc : ∀ (k : Int) (p : Oct), Oct.conj (Oct.smul k p) = Oct.smul k (Oct.conj p) := by
    intro k p; cases p; simp [Oct.conj, Oct.smul]; grind
  have hmul_sc_e0 : ∀ (k : Int) (p q : Oct), (Oct.mul p (Oct.smul k q)).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; cases p; cases q; simp [Oct.mul, Oct.smul]; grind
  have hn1 : (Oct.mul X.u1 (Oct.conj X.u1)).e0 = Oct.normSq X.u1 := by cases X.u1; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn1' : (Oct.mul (Oct.conj X.u1) X.u1).e0 = Oct.normSq X.u1 := by cases X.u1; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn2 : (Oct.mul X.u2 (Oct.conj X.u2)).e0 = Oct.normSq X.u2 := by cases X.u2; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn2' : (Oct.mul (Oct.conj X.u2) X.u2).e0 = Oct.normSq X.u2 := by cases X.u2; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn3 : (Oct.mul X.u3 (Oct.conj X.u3)).e0 = Oct.normSq X.u3 := by cases X.u3; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn3' : (Oct.mul (Oct.conj X.u3) X.u3).e0 = Oct.normSq X.u3 := by cases X.u3; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  simp only [Albert.mul2, Albert.adjoint, Albert.det, Albert.smul, Albert.id, hsc0]
  congr 1
  · simp only [hsub_conj, oct_conj_mul, hcc, hconj_sc, hmul_sub_e0, hmul_sc_e0, hn3, hn2']
    have ht1 : (Oct.mul X.u3 (Oct.mul X.u1 X.u2)).e0 = (Oct.mul (Oct.mul X.u1 X.u2) X.u3).e0 :=
      oct_mul_e0_comm X.u3 (Oct.mul X.u1 X.u2)
    have ht2 : (Oct.mul (Oct.conj X.u2) (Oct.mul (Oct.conj X.u1) (Oct.conj X.u3))).e0 =
        (Oct.mul (Oct.mul X.u1 X.u2) X.u3).e0 := by
      rw [oct_triple_re_conj X.u2 X.u3 X.u1, oct_re_associative, oct_triple_re_cyclic, oct_triple_re_cyclic, ← oct_re_associative]
    rw [ht1, ht2]; grind
  · simp only [hsub_conj, oct_conj_mul, hcc, hconj_sc, hmul_sub_e0, hmul_sc_e0, hn1, hn3']
    have htA : (Oct.mul (Oct.conj X.u3) (Oct.mul (Oct.conj X.u2) (Oct.conj X.u1))).e0 =
        (Oct.mul (Oct.mul X.u1 X.u2) X.u3).e0 := by
      rw [oct_triple_re_conj X.u3 X.u1 X.u2, oct_re_associative, oct_triple_re_cyclic, ← oct_re_associative]
    have htB : (Oct.mul X.u1 (Oct.mul X.u2 X.u3)).e0 = (Oct.mul (Oct.mul X.u1 X.u2) X.u3).e0 :=
      (oct_re_associative _ _ _).symm
    rw [htA, htB]; grind
  · simp only [hsub_conj, oct_conj_mul, hcc, hconj_sc, hmul_sub_e0, hmul_sc_e0, hn2, hn1']
    have htA : (Oct.mul X.u2 (Oct.mul X.u3 X.u1)).e0 = (Oct.mul (Oct.mul X.u1 X.u2) X.u3).e0 := by
      rw [oct_triple_re_cyclic, oct_triple_re_cyclic, ← oct_re_associative]
    have htB : (Oct.mul (Oct.conj X.u1) (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2))).e0 =
        (Oct.mul (Oct.mul X.u1 X.u2) X.u3).e0 :=
      oct_triple_re_conj X.u1 X.u2 X.u3
    rw [htA, htB]; grind
  · exact oct_freudenthal_offdiag_cancel X.a1 X.a2 X.a3 X.u1 X.u2 X.u3
  · exact oct_freudenthal_offdiag_cancel X.a2 X.a3 X.a1 X.u2 X.u3 X.u1
  · exact oct_freudenthal_offdiag_cancel X.a3 X.a1 X.a2 X.u3 X.u1 X.u2

/-- **27-Dimensional Exceptional Albert Cubic Cayley-Hamilton Theorem (`QM-020`):**
    For EVERY `X ∈ J_3(O(Z))`:
    `4 X³ - 4 Tr(X) X² + 4 S(X) X - 4 det(X) I₃ = 0` identically across all 27 components! -/
theorem albert_cubic_cayley_hamilton (X : Albert) :
    let X2 := Albert.mul2 X X
    let X3 := Albert.mul2 X X2
    Albert.add (Albert.add X3 (Albert.smul (-2 * Albert.trace X) X2))
               (Albert.add (Albert.smul (4 * Albert.quadFormS X) X)
                           (Albert.smul (-4 * Albert.det X) Albert.id)) = Albert.zero := by
  have hq := albert_two_adjoint_eq_quad X
  have hm := congrArg (Albert.mul2 X) hq
  rw [albert_mul2_smul_right, albert_freudenthal_adjoint_identity,
      albert_mul2_add_right, albert_mul2_add_right,
      albert_mul2_smul_right, albert_mul2_smul_right, albert_mul2_id_right] at hm
  have h_int_step : ∀ (k s a b c d : Int),
      2 * (2 * k * d) = a + (b + 2 * s * (2 * c)) →
      (a + b) + (4 * s * c + (-4 * k) * d) = 0 := by
    intro k s a b c d h; grind
  have h_oct_step : ∀ (k s : Int) (A B C D : Oct),
      Oct.smul 2 (Oct.smul (2 * k) D) =
        Oct.add A (Oct.add B (Oct.smul (2 * s) (Oct.smul 2 C))) →
      Oct.add (Oct.add A B)
        (Oct.add (Oct.smul (4 * s) C) (Oct.smul (-4 * k) D)) = Oct.zero := by
    intro k s A B C D h
    cases A; cases B; cases C; cases D
    simp only [Oct.smul, Oct.add, Oct.zero, Oct.mk.injEq] at h ⊢
    exact ⟨h_int_step _ _ _ _ _ _ h.1, h_int_step _ _ _ _ _ _ h.2.1,
           h_int_step _ _ _ _ _ _ h.2.2.1, h_int_step _ _ _ _ _ _ h.2.2.2.1,
           h_int_step _ _ _ _ _ _ h.2.2.2.2.1, h_int_step _ _ _ _ _ _ h.2.2.2.2.2.1,
           h_int_step _ _ _ _ _ _ h.2.2.2.2.2.2.1, h_int_step _ _ _ _ _ _ h.2.2.2.2.2.2.2⟩
  have hstep : ∀ (k s : Int) (A B C D : Albert),
      Albert.smul 2 (Albert.smul (2 * k) D) =
        Albert.add A (Albert.add B (Albert.smul (2 * s) (Albert.smul 2 C))) →
      Albert.add (Albert.add A B)
        (Albert.add (Albert.smul (4 * s) C) (Albert.smul (-4 * k) D)) = Albert.zero := by
    intro k s A B C D heq
    cases A; cases B; cases C; cases D
    simp only [Albert.smul, Albert.add, Albert.zero, Albert.mk.injEq] at heq ⊢
    exact ⟨h_int_step _ _ _ _ _ _ heq.1, h_int_step _ _ _ _ _ _ heq.2.1,
           h_int_step _ _ _ _ _ _ heq.2.2.1, h_oct_step _ _ _ _ _ _ heq.2.2.2.1,
           h_oct_step _ _ _ _ _ _ heq.2.2.2.2.1, h_oct_step _ _ _ _ _ _ heq.2.2.2.2.2⟩
  exact hstep (Albert.det X) (Albert.quadFormS X) _ _ _ _ hm

/-- Unnormalized rank-1 element `P(u,v)` in `J_3(O(Z))` satisfying `P# = 0`, `det P = 0`,
    `P o2 P = 2 * Tr(P) * P`, and universal Peirce primitivity `U_P(X) ∈ Z • P`
    (see `albert_op2_peirce_primitivity` below; `P / Tr(P)` is a primitive idempotent over `Q`;
    a manifold parametrization of `OP^2` is not formalized here). -/
def op2Point (u v : Oct) : Albert :=
  ⟨1, Oct.normSq u, Oct.normSq v, Oct.mul (Oct.conj u) v, Oct.conj v, u⟩

theorem albert_op2_primitive_idempotent (u v : Oct) :
    let P := op2Point u v
    Albert.adjoint P = Albert.zero ∧
    Albert.det P = 0 ∧
    Albert.mul2 P P = Albert.smul (2 * Albert.trace P) P := by
  have h1 : Albert.adjoint (op2Point u v) = Albert.zero := by
    have hnm : Oct.normSq (Oct.mul (Oct.conj u) v) = Oct.normSq u * Oct.normSq v := by
      rw [oct_degen_graves_eight_square]; congr 1; cases u; simp [Oct.normSq, Oct.conj]; grind
    have hnc : Oct.normSq (Oct.conj v) = Oct.normSq v := by cases v; simp [Oct.normSq, Oct.conj]; grind
    have hcc : ∀ (a : Oct), Oct.conj (Oct.conj a) = a := by intro a; cases a; simp [Oct.conj]
    have h1a : Oct.sub (Oct.mul (Oct.conj u) (Oct.conj (Oct.conj v))) (Oct.smul 1 (Oct.mul (Oct.conj u) v)) = Oct.zero := by
      rw [hcc]; generalize Oct.mul (Oct.conj u) v = w; cases w; simp [Oct.sub, Oct.smul, Oct.zero]
    have h2a : Oct.sub (Oct.mul (Oct.conj (Oct.mul (Oct.conj u) v)) (Oct.conj u)) (Oct.smul (Oct.normSq u) (Oct.conj v)) = Oct.zero := by
      rw [oct_conj_mul, hcc]
      have hc := oct_mul_conj_cancel_right (Oct.conj v) (Oct.conj u)
      rw [hcc] at hc
      have hnu : Oct.normSq (Oct.conj u) = Oct.normSq u := by cases u; simp [Oct.normSq, Oct.conj]; grind
      rw [hnu] at hc
      rw [hc]; generalize Oct.smul (Oct.normSq u) (Oct.conj v) = w; cases w; simp [Oct.sub, Oct.zero]
    have h3a : Oct.sub (Oct.mul (Oct.conj (Oct.conj v)) (Oct.conj (Oct.mul (Oct.conj u) v))) (Oct.smul (Oct.normSq v) u) = Oct.zero := by
      rw [hcc, oct_conj_mul, hcc]
      have hc := oct_mul_conj_cancel_left v u
      rw [hc]; generalize Oct.smul (Oct.normSq v) u = w; cases w; simp [Oct.sub, Oct.zero]
    simp only [op2Point, Albert.adjoint, Albert.zero, hnm, hnc]
    congr 1
    · omega
    · omega
    · omega
  have h2 : Albert.det (op2Point u v) = 0 := by
    have hm := albert_freudenthal_adjoint_identity (op2Point u v)
    rw [h1] at hm
    have hz : Albert.mul2 (op2Point u v) Albert.zero = Albert.zero := by
      have h0 : Albert.zero = Albert.smul 0 Albert.zero := by
        simp [Albert.zero, Albert.smul, Oct.smul, Oct.zero]
      calc Albert.mul2 (op2Point u v) Albert.zero
          = Albert.mul2 (op2Point u v) (Albert.smul 0 Albert.zero) := by rw [← h0]
        _ = Albert.smul 0 (Albert.mul2 (op2Point u v) Albert.zero) := albert_mul2_smul_right 0 _ _
        _ = Albert.zero := by
            generalize Albert.mul2 (op2Point u v) Albert.zero = W
            cases W with | mk a1 a2 a3 w1 w2 w3 =>
            cases w1; cases w2; cases w3
            simp [Albert.smul, Albert.zero, Oct.smul, Oct.zero]
    rw [hz] at hm
    have he := congrArg (fun a => a.a1) hm
    simp [Albert.zero, Albert.smul, Albert.id] at he
    omega
  have h3 : Albert.mul2 (op2Point u v) (op2Point u v) = Albert.smul (2 * Albert.trace (op2Point u v)) (op2Point u v) := by
    have hq := albert_two_adjoint_eq_quad (op2Point u v)
    rw [h1] at hq
    have hS : Albert.quadFormS (op2Point u v) = 0 := by
      have hnm : Oct.normSq (Oct.mul (Oct.conj u) v) = Oct.normSq u * Oct.normSq v := by
        rw [oct_degen_graves_eight_square]; congr 1; cases u; simp [Oct.normSq, Oct.conj]; grind
      have hnc : Oct.normSq (Oct.conj v) = Oct.normSq v := by cases v; simp [Oct.normSq, Oct.conj]; grind
      simp only [op2Point, Albert.quadFormS, hnm, hnc]; grind
    rw [hS] at hq
    have h_int_idemp : ∀ (t p m q : Int),
        2 * 0 = m + ((-2 * t) * p + 2 * 0 * q) → m = 2 * t * p := by
      intro t p m q h; grind
    have h_oct_idemp : ∀ (t : Int) (P M Q : Oct),
        Oct.smul 2 Oct.zero = Oct.add M (Oct.add (Oct.smul (-2 * t) P) (Oct.smul (2 * 0) Q)) →
        M = Oct.smul (2 * t) P := by
      intro t P M Q h
      cases P; cases M; cases Q
      simp only [Oct.smul, Oct.add, Oct.zero, Oct.mk.injEq] at h ⊢
      exact ⟨h_int_idemp _ _ _ _ h.1, h_int_idemp _ _ _ _ h.2.1,
             h_int_idemp _ _ _ _ h.2.2.1, h_int_idemp _ _ _ _ h.2.2.2.1,
             h_int_idemp _ _ _ _ h.2.2.2.2.1, h_int_idemp _ _ _ _ h.2.2.2.2.2.1,
             h_int_idemp _ _ _ _ h.2.2.2.2.2.2.1, h_int_idemp _ _ _ _ h.2.2.2.2.2.2.2⟩
    have h_alb_idemp : ∀ (t : Int) (P M Q : Albert),
        Albert.smul 2 Albert.zero = Albert.add M (Albert.add (Albert.smul (-2 * t) P) (Albert.smul (2 * 0) Q)) →
        M = Albert.smul (2 * t) P := by
      intro t P M Q h
      cases P; cases M; cases Q
      simp only [Albert.smul, Albert.add, Albert.zero, Albert.mk.injEq] at h ⊢
      exact ⟨h_int_idemp _ _ _ _ h.1, h_int_idemp _ _ _ _ h.2.1,
             h_int_idemp _ _ _ _ h.2.2.1, h_oct_idemp _ _ _ _ h.2.2.2.1,
             h_oct_idemp _ _ _ _ h.2.2.2.2.1, h_oct_idemp _ _ _ _ h.2.2.2.2.2⟩
    exact h_alb_idemp (Albert.trace (op2Point u v)) (op2Point u v) (Albert.mul2 (op2Point u v) (op2Point u v)) Albert.id hq
  exact ⟨h1, h2, h3⟩

/-- Explicit instance checking the Jordan identity `(X² ∘ Y) ∘ X = X² ∘ (Y ∘ X)` on one concrete
    pair `(X, Y)` while witnessing strict non-associativity `(X ∘ Y) ∘ Z ≠ X ∘ (Y ∘ Z)`
    (see `albert_universal_jordan_identity` below for the universal proof across ALL `X, Y ∈ J_3(O(Z))`). -/
theorem albert_exceptional_jordan_identity_witness :
    let X : Albert := ⟨1, -2, 3, Oct.basis 1, Oct.basis 2, Oct.basis 3⟩
    let Y : Albert := ⟨2, 1, -1, Oct.basis 4, Oct.basis 5, Oct.basis 6⟩
    let Z : Albert := ⟨0, 3, 1, Oct.basis 7, Oct.basis 1, Oct.basis 5⟩
    let X2 := Albert.mul2 X X
    Albert.mul2 (Albert.mul2 X2 Y) X = Albert.mul2 X2 (Albert.mul2 Y X) ∧
    Albert.mul2 (Albert.mul2 X Y) Z ≠ Albert.mul2 X (Albert.mul2 Y Z) := by
  dsimp only
  have hX2 : Albert.mul2 ⟨1, -2, 3, Oct.basis 1, Oct.basis 2, Oct.basis 3⟩
                         ⟨1, -2, 3, Oct.basis 1, Oct.basis 2, Oct.basis 3⟩ =
      ⟨6, 12, 22, ⟨0, 2, 0, 0, 0, -2, 0, 0⟩, ⟨0, 0, 8, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, -2, -2, 0, 0, 0⟩⟩ := by decide
  have hX2Y : Albert.mul2
      ⟨6, 12, 22, ⟨0, 2, 0, 0, 0, -2, 0, 0⟩, ⟨0, 0, 8, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, -2, -2, 0, 0, 0⟩⟩
      ⟨2, 1, -1, Oct.basis 4, Oct.basis 5, Oct.basis 6⟩ =
      ⟨24, 24, -44, ⟨0, 0, 0, 0, 34, 0, 0, -10⟩, ⟨2, -2, 8, 0, 0, 26, 2, 2⟩, ⟨2, 8, 0, -6, -6, 2, 16, 0⟩⟩ := by decide
  have hYX : Albert.mul2 ⟨2, 1, -1, Oct.basis 4, Oct.basis 5, Oct.basis 6⟩
                         ⟨1, -2, 3, Oct.basis 1, Oct.basis 2, Oct.basis 3⟩ =
      ⟨4, -4, -6, ⟨0, 0, 1, 0, 1, 0, 0, -1⟩, ⟨0, 0, 1, 0, 0, 3, -1, 0⟩, ⟨0, 1, 0, 3, 0, 0, -2, 0⟩⟩ := by decide
  have hXY : Albert.mul2 ⟨1, -2, 3, Oct.basis 1, Oct.basis 2, Oct.basis 3⟩
                         ⟨2, 1, -1, Oct.basis 4, Oct.basis 5, Oct.basis 6⟩ =
      ⟨4, -4, -6, ⟨0, 0, 1, 0, 1, 0, 0, -1⟩, ⟨0, 0, 1, 0, 0, 3, -1, 0⟩, ⟨0, 1, 0, 3, 0, 0, -2, 0⟩⟩ := by decide
  have hYZ : Albert.mul2 ⟨2, 1, -1, Oct.basis 4, Oct.basis 5, Oct.basis 6⟩
                         ⟨0, 3, 1, Oct.basis 7, Oct.basis 1, Oct.basis 5⟩ =
      ⟨0, 6, -2, ⟨-1, 0, 0, 0, 4, 1, 0, 0⟩, ⟨0, 1, -1, 0, 0, 1, 0, 1⟩, ⟨0, 0, -1, 0, 1, 3, 3, 0⟩⟩ := by decide
  constructor
  · rw [hX2, hX2Y, hYX]; decide
  · rw [hXY, hYZ]; decide

-- ============================================================================
-- UNIVERSAL 27D EXCEPTIONAL ALBERT JORDAN IDENTITY (FOR ALL X, Y ∈ J_3(O(Z)))
-- ZERO DEGREE-4 COORDINATE EXPANSION: PURE MOUFANG + C_3 SYMMETRY + BILINEARITY
-- ============================================================================

private theorem oct_cc (a : Oct) : Oct.conj (Oct.conj a) = a := by
  cases a; simp [Oct.conj]

private theorem oct_normSq_conj (a : Oct) : Oct.normSq (Oct.conj a) = Oct.normSq a := by
  cases a; simp [Oct.normSq, Oct.conj]; grind

private theorem oct_conj_add (a b : Oct) :
    Oct.conj (Oct.add a b) = Oct.add (Oct.conj a) (Oct.conj b) := by
  cases a; cases b; simp [Oct.conj, Oct.add]; grind

private theorem oct_conj_sub (a b : Oct) :
    Oct.conj (Oct.sub a b) = Oct.sub (Oct.conj a) (Oct.conj b) := by
  cases a; cases b; simp [Oct.conj, Oct.sub]; grind

private theorem oct_conj_smul (k : Int) (a : Oct) :
    Oct.conj (Oct.smul k a) = Oct.smul k (Oct.conj a) := by
  cases a; simp [Oct.conj, Oct.smul]; grind

private theorem oct_mul_add_l' (a b c : Oct) :
    Oct.mul (Oct.add a b) c = Oct.add (Oct.mul a c) (Oct.mul b c) := by
  cases a; cases b; cases c; simp [Oct.mul, Oct.add]; grind

private theorem oct_mul_add_r' (a b c : Oct) :
    Oct.mul a (Oct.add b c) = Oct.add (Oct.mul a b) (Oct.mul a c) := by
  cases a; cases b; cases c; simp [Oct.mul, Oct.add]; grind

private theorem oct_mul_sub_l' (a b c : Oct) :
    Oct.mul (Oct.sub a b) c = Oct.sub (Oct.mul a c) (Oct.mul b c) := by
  cases a; cases b; cases c; simp [Oct.mul, Oct.sub]; grind

private theorem oct_mul_sub_r' (a b c : Oct) :
    Oct.mul a (Oct.sub b c) = Oct.sub (Oct.mul a b) (Oct.mul a c) := by
  cases a; cases b; cases c; simp [Oct.mul, Oct.sub]; grind

private theorem oct_mul_smul_l' (k : Int) (a b : Oct) :
    Oct.mul (Oct.smul k a) b = Oct.smul k (Oct.mul a b) := by
  cases a; cases b; simp [Oct.mul, Oct.smul]; grind

private theorem oct_mul_smul_r' (k : Int) (a b : Oct) :
    Oct.mul a (Oct.smul k b) = Oct.smul k (Oct.mul a b) := by
  cases a; cases b; simp [Oct.mul, Oct.smul]; grind

private theorem oct_mul_zero_l' (a : Oct) : Oct.mul Oct.zero a = Oct.zero := by
  cases a; simp [Oct.mul, Oct.zero]

private theorem oct_mul_zero_r' (a : Oct) : Oct.mul a Oct.zero = Oct.zero := by
  cases a; simp [Oct.mul, Oct.zero]

private theorem oct_conj_mul_cancel_left (x y : Oct) :
    Oct.mul (Oct.conj x) (Oct.mul x y) = Oct.smul (Oct.normSq x) y := by
  have h := oct_mul_conj_cancel_left (Oct.conj x) y
  rw [oct_cc, oct_normSq_conj] at h; exact h

private theorem oct_conj_mul_cancel_right (x y : Oct) :
    Oct.mul (Oct.mul x y) (Oct.conj y) = Oct.smul (Oct.normSq y) x := by
  have h := oct_mul_conj_cancel_right x (Oct.conj y)
  rw [oct_cc, oct_normSq_conj] at h; exact h

private theorem oct_axa_plus_norm_conj (a x : Oct) :
    Oct.add (Oct.mul a (Oct.mul x a)) (Oct.smul (Oct.normSq a) (Oct.conj x)) =
      Oct.smul (2 * (Oct.mul x a).e0) a := by
  cases a; cases x; simp [Oct.add, Oct.mul, Oct.smul, Oct.normSq, Oct.conj]; grind

private theorem oct_mid_moufang_norm (a b c : Oct) :
    Oct.add (Oct.mul (Oct.mul a b) (Oct.mul c a))
            (Oct.smul (Oct.normSq a) (Oct.mul (Oct.conj c) (Oct.conj b))) =
      Oct.smul (2 * (Oct.mul (Oct.mul a b) c).e0) a := by
  have h := oct_axa_plus_norm_conj a (Oct.mul b c)
  rw [← oct_middle_moufang b c a, oct_conj_mul b c] at h
  have hre : (Oct.mul (Oct.mul b c) a).e0 = (Oct.mul (Oct.mul a b) c).e0 := by
    rw [oct_re_associative, oct_triple_re_cyclic, oct_triple_re_cyclic, ← oct_re_associative]
  rw [hre] at h
  exact h

private theorem oct_left_moufang_norm (a w b : Oct) :
    Oct.mul a (Oct.mul w (Oct.mul a b)) =
      Oct.sub (Oct.smul (2 * (Oct.mul w a).e0) (Oct.mul a b))
              (Oct.smul (Oct.normSq a) (Oct.mul (Oct.conj w) b)) := by
  rw [oct_left_moufang w b a, oct_flexible a w]
  have h := oct_axa_plus_norm_conj a w
  have hm := congrArg (fun t => Oct.mul t b) h
  rw [oct_mul_add_l', oct_mul_smul_l', oct_mul_smul_l'] at hm
  generalize Oct.mul (Oct.mul a (Oct.mul w a)) b = L at hm ⊢
  generalize Oct.smul (Oct.normSq a) (Oct.mul (Oct.conj w) b) = A at hm ⊢
  generalize Oct.smul (2 * (Oct.mul w a).e0) (Oct.mul a b) = B at hm ⊢
  cases L; cases A; cases B; simp [Oct.add, Oct.sub] at hm ⊢; grind

private theorem oct_right_moufang_norm (b w a : Oct) :
    Oct.mul (Oct.mul (Oct.mul b a) w) a =
      Oct.sub (Oct.smul (2 * (Oct.mul a w).e0) (Oct.mul b a))
              (Oct.smul (Oct.normSq a) (Oct.mul b (Oct.conj w))) := by
  have h := congrArg Oct.conj (oct_left_moufang_norm (Oct.conj a) (Oct.conj w) (Oct.conj b))
  simp only [oct_conj_mul, oct_conj_sub, oct_conj_smul, oct_cc, oct_normSq_conj] at h
  have hre : (Oct.mul (Oct.conj w) (Oct.conj a)).e0 = (Oct.mul a w).e0 := by
    have hc : (Oct.mul (Oct.conj w) (Oct.conj a)).e0 = (Oct.conj (Oct.mul a w)).e0 := by
      rw [oct_conj_mul]
    rw [hc]; rfl
  rw [hre] at h
  exact h

private theorem oct_left_pol (a b d : Oct) :
    Oct.add (Oct.mul a (Oct.mul (Oct.conj b) d)) (Oct.mul b (Oct.mul (Oct.conj a) d)) =
      Oct.smul (2 * (Oct.mul a (Oct.conj b)).e0) d := by
  cases a; cases b; cases d; simp [Oct.add, Oct.mul, Oct.conj, Oct.smul]; grind

private theorem oct_right_pol (d a b : Oct) :
    Oct.add (Oct.mul (Oct.mul d (Oct.conj a)) b) (Oct.mul (Oct.mul d (Oct.conj b)) a) =
      Oct.smul (2 * (Oct.mul a (Oct.conj b)).e0) d := by
  cases d; cases a; cases b; simp [Oct.add, Oct.mul, Oct.conj, Oct.smul]; grind

/-- Polarized Middle Moufang norm identity (Identity A, zero degree-4 expansion):
    `(x*b)*(c*y) + (y*b)*(c*x) + 2*Re(x*ȳ)*(c̄*b̄) = 2*Re((x*b)*c)*y + 2*Re((y*b)*c)*x`. -/
private theorem oct_pol_mid_moufang (x y b c : Oct) :
    Oct.add (Oct.add (Oct.mul (Oct.mul x b) (Oct.mul c y))
                     (Oct.mul (Oct.mul y b) (Oct.mul c x)))
            (Oct.smul (2 * (Oct.mul x (Oct.conj y)).e0) (Oct.mul (Oct.conj c) (Oct.conj b))) =
      Oct.add (Oct.smul (2 * (Oct.mul (Oct.mul x b) c).e0) y)
              (Oct.smul (2 * (Oct.mul (Oct.mul y b) c).e0) x) := by
  have hxy := oct_mid_moufang_norm (Oct.add x y) b c
  have hx := oct_mid_moufang_norm x b c
  have hy := oct_mid_moufang_norm y b c
  have hnorm : Oct.normSq (Oct.add x y) = Oct.normSq x + Oct.normSq y + 2 * (Oct.mul x (Oct.conj y)).e0 := by
    cases x; cases y; simp [Oct.normSq, Oct.add, Oct.mul, Oct.conj]; grind
  have hre : (Oct.mul (Oct.mul (Oct.add x y) b) c).e0 =
      (Oct.mul (Oct.mul x b) c).e0 + (Oct.mul (Oct.mul y b) c).e0 := by
    rw [oct_mul_add_l', oct_mul_add_l']; rfl
  rw [hnorm, hre] at hxy
  simp only [oct_mul_add_l', oct_mul_add_r'] at hxy
  clear hnorm hre
  generalize Oct.mul (Oct.mul x b) (Oct.mul c x) = pxx at hxy hx
  generalize Oct.mul (Oct.mul y b) (Oct.mul c y) = pyy at hxy hy
  generalize Oct.mul (Oct.mul x b) (Oct.mul c y) = pxy at hxy ⊢
  generalize Oct.mul (Oct.mul y b) (Oct.mul c x) = pyx at hxy ⊢
  generalize Oct.mul (Oct.conj c) (Oct.conj b) = cb at hxy hx hy ⊢
  generalize Oct.normSq x = nx at hxy hx
  generalize Oct.normSq y = ny at hxy hy
  generalize (Oct.mul x (Oct.conj y)).e0 = dxy at hxy ⊢
  generalize (Oct.mul (Oct.mul x b) c).e0 = rx at hxy hx ⊢
  generalize (Oct.mul (Oct.mul y b) c).e0 = ry at hxy hy ⊢
  cases pxx; cases pyy; cases pxy; cases pyx; cases cb; cases x; cases y
  simp only [Oct.add, Oct.smul, Oct.mk.injEq] at hxy hx hy ⊢
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem oct_triple_re_conj_l (a b c : Oct) :
    (Oct.mul (Oct.mul a b) c).e0 = (Oct.mul (Oct.mul (Oct.conj c) (Oct.conj b)) (Oct.conj a)).e0 := by
  have hc : (Oct.mul (Oct.mul (Oct.conj c) (Oct.conj b)) (Oct.conj a)).e0 =
      (Oct.conj (Oct.mul a (Oct.mul b c))).e0 := by
    simp only [oct_conj_mul]
  rw [hc]
  exact oct_re_associative a b c

/-- Four-octonion Jordan cancellation identity (Identity B, proved in 10 lines from Identity A + polarizations):
    `(w*(b*y))*x + y*((x*b)*w) + 2*Re((y*x)*w̄)*b̄ = 2*Re((b̄*x̄)*ȳ)*w + 2*Re(b̄*w̄)*(y*x)`. -/
private theorem oct_jordan_4_identity (w b x y : Oct) :
    Oct.add (Oct.add (Oct.mul (Oct.mul w (Oct.mul b y)) x)
                     (Oct.mul y (Oct.mul (Oct.mul x b) w)))
            (Oct.smul (2 * (Oct.mul (Oct.mul y x) (Oct.conj w)).e0) (Oct.conj b)) =
      Oct.add (Oct.smul (2 * (Oct.mul (Oct.mul (Oct.conj b) (Oct.conj x)) (Oct.conj y)).e0) w)
              (Oct.smul (2 * (Oct.mul (Oct.conj b) (Oct.conj w)).e0) (Oct.mul y x)) := by
  have h1 := oct_right_pol w (Oct.mul (Oct.conj y) (Oct.conj b)) x
  rw [oct_conj_mul, oct_cc, oct_cc] at h1
  have h2 := oct_left_pol y (Oct.mul (Oct.conj b) (Oct.conj x)) w
  rw [oct_conj_mul, oct_cc, oct_cc] at h2
  have hA := oct_pol_mid_moufang w (Oct.conj b) (Oct.conj x) (Oct.conj y)
  simp only [oct_cc] at hA
  have hr1 : (Oct.mul (Oct.mul (Oct.conj y) (Oct.conj b)) (Oct.conj x)).e0 =
      (Oct.mul (Oct.mul (Oct.conj b) (Oct.conj x)) (Oct.conj y)).e0 := by
    rw [oct_re_associative, oct_triple_re_cyclic, ← oct_re_associative]
  have hr2 : (Oct.mul y (Oct.mul x b)).e0 =
      (Oct.mul (Oct.mul (Oct.conj b) (Oct.conj x)) (Oct.conj y)).e0 := by
    rw [← oct_re_associative, oct_triple_re_conj_l]
  have hr3 : (Oct.mul (Oct.mul w (Oct.conj x)) (Oct.conj y)).e0 =
      (Oct.mul (Oct.mul y x) (Oct.conj w)).e0 := by
    rw [oct_triple_re_conj_l, oct_cc, oct_cc]
  have hr4 : (Oct.mul w b).e0 = (Oct.mul (Oct.conj b) (Oct.conj w)).e0 := by
    have hc : (Oct.mul (Oct.conj b) (Oct.conj w)).e0 = (Oct.conj (Oct.mul w b)).e0 := by rw [oct_conj_mul]
    rw [hc]; rfl
  rw [hr1] at h1
  rw [hr2] at h2
  rw [hr3, hr4] at hA
  clear hr1 hr2 hr3 hr4
  generalize (Oct.mul (Oct.mul (Oct.conj b) (Oct.conj x)) (Oct.conj y)).e0 = K at h1 h2 hA ⊢
  generalize (Oct.mul (Oct.mul y x) (Oct.conj w)).e0 = M at hA ⊢
  generalize (Oct.mul (Oct.conj b) (Oct.conj w)).e0 = N at hA ⊢
  generalize Oct.mul (Oct.mul w (Oct.mul b y)) x = t1 at h1 ⊢
  generalize Oct.mul (Oct.mul w (Oct.conj x)) (Oct.mul (Oct.conj y) (Oct.conj b)) = s1 at h1 hA
  generalize Oct.mul y (Oct.mul (Oct.mul x b) w) = t2 at h2 ⊢
  generalize Oct.mul (Oct.mul (Oct.conj b) (Oct.conj x)) (Oct.mul (Oct.conj y) w) = s2 at h2 hA
  generalize Oct.mul y x = yx at hA ⊢
  generalize Oct.conj b = bc at hA ⊢
  cases t1; cases s1; cases t2; cases s2; cases yx; cases bc; cases w
  simp only [Oct.add, Oct.smul, Oct.mk.injEq] at h1 h2 hA ⊢
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem albert_cyc_mul2 (X Y : Albert) :
    Albert.cyc (Albert.mul2 X Y) = Albert.mul2 (Albert.cyc X) (Albert.cyc Y) := by
  cases X; cases Y
  simp only [Albert.cyc, Albert.mul2, Albert.mk.injEq]
  refine ⟨by omega, by omega, trivial, trivial, trivial, trivial⟩

private theorem albert_cyc3 (X : Albert) : Albert.cyc (Albert.cyc (Albert.cyc X)) = X := rfl

private theorem albert_cyc_adjoint (X : Albert) :
    Albert.cyc (Albert.adjoint X) = Albert.adjoint (Albert.cyc X) := by
  rfl

private theorem albert_cyc_inj {X Y : Albert} (h : Albert.cyc X = Albert.cyc Y) : X = Y := by
  cases X; cases Y; simp only [Albert.cyc, Albert.mk.injEq] at h
  rcases h with ⟨h2, h3, h1, u2, u3, u1⟩
  subst h1; subst h2; subst h3; subst u1; subst u2; subst u3; rfl

private theorem albert_mul2_add_left (X Y Z : Albert) :
    Albert.mul2 (Albert.add X Y) Z = Albert.add (Albert.mul2 X Z) (Albert.mul2 Y Z) := by
  rw [albert_mul2_comm, albert_mul2_add_right, albert_mul2_comm Z X, albert_mul2_comm Z Y]

private theorem albert_mul2_smul_left (c : Int) (X Y : Albert) :
    Albert.mul2 (Albert.smul c X) Y = Albert.smul c (Albert.mul2 X Y) := by
  rw [albert_mul2_comm, albert_mul2_smul_right, albert_mul2_comm]

/-- Case 1 of Degree-3 Adjoint Associator (`Y = E_1`): `(X# ∘₂ E_1) ∘₂ X = X# ∘₂ (E_1 ∘₂ X)`. -/
private theorem albert_adjoint_assoc_e1 (X : Albert) :
    Albert.mul2 (Albert.mul2 (Albert.adjoint X) Albert.e1) X =
      Albert.mul2 (Albert.adjoint X) (Albert.mul2 Albert.e1 X) := by
  have hz : ∀ (a : Oct), Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ (a : Oct), Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have hsc1 : ∀ (a : Oct), Oct.smul 1 a = a := by intro a; cases a; simp [Oct.smul]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have h0s : ∀ (a : Oct), Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  simp only [Albert.mul2, Albert.e1, Int.zero_add, Int.add_zero, Int.mul_zero, Int.zero_mul,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, hsc1, h0s, hz, hzl, hze0]
  congr 1
  · grind
  · simp only [Albert.adjoint, oct_conj_sub, oct_conj_mul, oct_cc, oct_conj_smul,
               oct_mul_sub_r', oct_mul_sub_l', oct_mul_smul_r', oct_mul_smul_l',
               oct_conj_mul_cancel_left, oct_conj_mul_cancel_right]
    generalize Oct.mul (Oct.conj X.u1) (Oct.conj X.u3) = P
    cases X.u2; cases P
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · simp only [Albert.adjoint, oct_conj_sub, oct_conj_mul, oct_cc, oct_conj_smul,
               oct_mul_sub_r', oct_mul_sub_l', oct_mul_smul_r', oct_mul_smul_l',
               oct_conj_mul_cancel_left, oct_conj_mul_cancel_right]
    generalize Oct.mul (Oct.conj X.u2) (Oct.conj X.u1) = P
    cases X.u3; cases P
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Case 2 of Degree-3 Adjoint Associator (`Y = F_1(w)`): split by slot so each proof uses <30k heartbeats. -/
private theorem albert_adjoint_assoc_f1_a1 (X : Albert) (w : Oct) :
    (Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.f1 w)) X).a1 =
      (Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.f1 w) X)).a1 := by
  have hz : ∀ (a : Oct), Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ (a : Oct), Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have h0s : ∀ (a : Oct), Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have h2z : ∀ (k : Int), 2 * k * 0 = 0 := by intro k; omega
  have h20 : (2 : Int) * 0 = 0 := rfl
  simp only [Albert.mul2, Albert.f1, h2z, h20, Int.zero_add, Int.add_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0]
  have h1 : (Oct.mul (Oct.mul (Oct.conj (Albert.adjoint X).u2) (Oct.conj w)) (Oct.conj X.u3)).e0 =
      (Oct.mul (Oct.conj (Albert.adjoint X).u2) (Oct.mul (Oct.conj w) (Oct.conj X.u3))).e0 :=
    oct_re_associative _ _ _
  have h2 : (Oct.mul (Oct.conj (Oct.mul (Oct.conj w) (Oct.conj (Albert.adjoint X).u3))) X.u2).e0 =
      (Oct.mul (Albert.adjoint X).u3 (Oct.conj (Oct.mul (Oct.conj X.u2) (Oct.conj w)))).e0 := by
    simp only [oct_conj_mul, oct_cc]
    exact oct_re_associative _ _ _
  rw [h1, h2]; grind

private theorem albert_adjoint_assoc_f1_a2 (X : Albert) (w : Oct) :
    (Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.f1 w)) X).a2 =
      (Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.f1 w) X)).a2 := by
  have hz : ∀ (a : Oct), Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ (a : Oct), Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have h0s : ∀ (a : Oct), Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hmul_e0_conj : ∀ (p q : Oct), (Oct.mul p (Oct.conj q)).e0 = (Oct.mul (Oct.conj p) q).e0 := oct_mul_conj_e0_comm
  have hmul_smul_e0_l : ∀ (k : Int) (p q : Oct), (Oct.mul (Oct.smul k p) q).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; rw [oct_mul_smul_l']; rfl
  have hmul_smul_e0_r : ∀ (k : Int) (p q : Oct), (Oct.mul p (Oct.smul k q)).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; rw [oct_mul_smul_r']; rfl
  have hsmul_e0 : ∀ (k : Int) (p : Oct), (Oct.smul k p).e0 = k * p.e0 := fun _ _ => rfl
  have hsub_e0 : ∀ (p q : Oct), (Oct.sub p q).e0 = p.e0 - q.e0 := fun _ _ => rfl
  have h2z : ∀ (k : Int), 2 * k * 0 = 0 := by intro k; omega
  have h20 : (2 : Int) * 0 = 0 := rfl
  simp only [Albert.mul2, Albert.f1, h2z, h20, Int.zero_add, Int.add_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0]
  have h1 : (Oct.mul (Oct.conj (Oct.mul (Oct.conj (Albert.adjoint X).u2) (Oct.conj w))) X.u3).e0 =
      (Oct.mul w (Oct.mul (Albert.adjoint X).u2 X.u3)).e0 := by
    rw [oct_conj_mul, oct_cc, oct_cc, oct_re_associative]
  have h2 : (Oct.mul (Albert.adjoint X).u1 (Oct.conj (Oct.smul (X.a2 + X.a3) w))).e0 =
      (X.a2 + X.a3) * (Oct.mul (Albert.adjoint X).u1 (Oct.conj w)).e0 := by
    rw [oct_conj_smul, hmul_smul_e0_r]
  have h3 : (Oct.mul (Oct.smul ((Albert.adjoint X).a2 + (Albert.adjoint X).a3) w) (Oct.conj X.u1)).e0 =
      ((Albert.adjoint X).a2 + (Albert.adjoint X).a3) * (Oct.mul w (Oct.conj X.u1)).e0 := by
    rw [hmul_smul_e0_l]
  have h4 : (Oct.mul (Oct.conj (Albert.adjoint X).u3) (Oct.mul (Oct.conj X.u2) (Oct.conj w))).e0 =
      (Oct.mul (Oct.conj w) (Oct.mul (Oct.conj (Albert.adjoint X).u3) (Oct.conj X.u2))).e0 := by
    rw [oct_triple_re_cyclic, oct_triple_re_cyclic]
  rw [h1, h2, h3, h4]
  simp only [Albert.adjoint, oct_conj_sub, oct_conj_mul, oct_cc, oct_conj_smul,
             oct_mul_sub_l', oct_mul_sub_r', oct_mul_smul_l', oct_mul_smul_r',
             oct_conj_mul_cancel_right, hsub_e0, hsmul_e0]
  have hre1 : (Oct.mul (Oct.conj (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2))) w).e0 =
      (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 :=
    (hmul_e0_conj _ _).symm
  have hre2 : (Oct.mul (Oct.conj w) X.u1).e0 = (Oct.mul w (Oct.conj X.u1)).e0 :=
    (hmul_e0_conj _ _).symm
  have hre3 : (Oct.mul X.u1 (Oct.conj w)).e0 = (Oct.mul w (Oct.conj X.u1)).e0 := by
    rw [oct_mul_e0_comm, hmul_e0_conj]
  have hre5 : (Oct.mul (Oct.conj w) (Oct.mul (Oct.mul X.u1 X.u2) (Oct.conj X.u2))).e0 =
      Oct.normSq X.u2 * (Oct.mul w (Oct.conj X.u1)).e0 := by
    rw [oct_conj_mul_cancel_right, hmul_smul_e0_r, hre2]
  have hre6 : (Oct.mul w (Oct.mul (Oct.mul (Oct.conj X.u1) (Oct.conj X.u3)) X.u3)).e0 =
      Oct.normSq X.u3 * (Oct.mul w (Oct.conj X.u1)).e0 := by
    rw [oct_mul_conj_cancel_right, hmul_smul_e0_r]
  have hre7 : (Oct.mul w (Oct.mul X.u2 X.u3)).e0 =
      (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 := by
    rw [← oct_re_associative, oct_triple_re_conj_l]
  have hre8 : (Oct.mul (Oct.conj w) (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2))).e0 =
      (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 :=
    oct_mul_e0_comm _ _
  simp only [hre2, hre3, hre6, hre7, hre8]
  clear hz hzl hsc0 h0s hcz hze0 hmul_e0_conj hmul_smul_e0_l hmul_smul_e0_r hsmul_e0 hsub_e0 h2z h20 h1 h2 h3 h4 hre1 hre2 hre3 hre5 hre6 hre7 hre8
  grind

private theorem albert_adjoint_assoc_f1_a3 (X : Albert) (w : Oct) :
    (Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.f1 w)) X).a3 =
      (Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.f1 w) X)).a3 := by
  have hz : ∀ (a : Oct), Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ (a : Oct), Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have h0s : ∀ (a : Oct), Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hmul_e0_conj : ∀ (p q : Oct), (Oct.mul p (Oct.conj q)).e0 = (Oct.mul (Oct.conj p) q).e0 := oct_mul_conj_e0_comm
  have hmul_smul_e0_l : ∀ (k : Int) (p q : Oct), (Oct.mul (Oct.smul k p) q).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; rw [oct_mul_smul_l']; rfl
  have hmul_smul_e0_r : ∀ (k : Int) (p q : Oct), (Oct.mul p (Oct.smul k q)).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; rw [oct_mul_smul_r']; rfl
  have hsmul_e0 : ∀ (k : Int) (p : Oct), (Oct.smul k p).e0 = k * p.e0 := fun _ _ => rfl
  have hsub_e0 : ∀ (p q : Oct), (Oct.sub p q).e0 = p.e0 - q.e0 := fun _ _ => rfl
  have h2z : ∀ (k : Int), 2 * k * 0 = 0 := by intro k; omega
  have h20 : (2 : Int) * 0 = 0 := rfl
  simp only [Albert.mul2, Albert.f1, h2z, h20, Int.zero_add, Int.add_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0]
  have h1 : (Oct.mul (Oct.mul (Oct.conj w) (Oct.conj (Albert.adjoint X).u3)) (Oct.conj X.u2)).e0 =
      (Oct.mul (Oct.conj w) (Oct.mul (Oct.conj (Albert.adjoint X).u3) (Oct.conj X.u2))).e0 :=
    oct_re_associative _ _ _
  have h2 : (Oct.mul (Oct.conj (Oct.smul ((Albert.adjoint X).a2 + (Albert.adjoint X).a3) w)) X.u1).e0 =
      ((Albert.adjoint X).a2 + (Albert.adjoint X).a3) * (Oct.mul (Oct.conj w) X.u1).e0 := by
    rw [oct_conj_smul, hmul_smul_e0_l]
  have h3 : (Oct.mul (Albert.adjoint X).u2 (Oct.conj (Oct.mul (Oct.conj w) (Oct.conj X.u3)))).e0 =
      (Oct.mul w (Oct.mul (Albert.adjoint X).u2 X.u3)).e0 := by
    rw [oct_conj_mul, oct_cc, oct_cc, oct_triple_re_cyclic, oct_triple_re_cyclic]
  have h4 : (Oct.mul (Oct.conj (Albert.adjoint X).u1) (Oct.smul (X.a2 + X.a3) w)).e0 =
      (X.a2 + X.a3) * (Oct.mul (Oct.conj (Albert.adjoint X).u1) w).e0 := by
    rw [hmul_smul_e0_r]
  rw [h1, h2, h3, h4]
  simp only [Albert.adjoint, oct_conj_sub, oct_conj_mul, oct_cc, oct_conj_smul,
             oct_mul_sub_l', oct_mul_sub_r', oct_mul_smul_l', oct_mul_smul_r',
             oct_conj_mul_cancel_right, hsub_e0, hsmul_e0]
  have hre2 : (Oct.mul (Oct.conj w) X.u1).e0 = (Oct.mul w (Oct.conj X.u1)).e0 :=
    (hmul_e0_conj _ _).symm
  have hre3 : (Oct.mul (Oct.conj X.u1) w).e0 = (Oct.mul w (Oct.conj X.u1)).e0 := by
    rw [oct_mul_e0_comm]
  have hre6 : (Oct.mul w (Oct.mul (Oct.mul (Oct.conj X.u1) (Oct.conj X.u3)) X.u3)).e0 =
      Oct.normSq X.u3 * (Oct.mul w (Oct.conj X.u1)).e0 := by
    rw [oct_mul_conj_cancel_right, hmul_smul_e0_r]
  have hre7 : (Oct.mul w (Oct.mul X.u2 X.u3)).e0 =
      (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 := by
    rw [← oct_re_associative, oct_triple_re_conj_l]
  have hre8 : (Oct.mul (Oct.conj w) (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2))).e0 =
      (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 :=
    oct_mul_e0_comm _ _
  have hre9 : (Oct.mul (Oct.mul X.u2 X.u3) w).e0 =
      (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 := by
    rw [oct_mul_e0_comm (Oct.mul X.u2 X.u3) w]; exact hre7
  simp only [hre2, hre3, hre6, hre7, hre8, hre9]
  clear hz hzl hsc0 h0s hcz hze0 hmul_e0_conj hmul_smul_e0_l hmul_smul_e0_r hsmul_e0 hsub_e0 h2z h20 h1 h2 h3 h4 hre2 hre3 hre6 hre7 hre8 hre9
  grind

private theorem albert_adjoint_assoc_f1_u1 (X : Albert) (w : Oct) :
    (Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.f1 w)) X).u1 =
      (Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.f1 w) X)).u1 := by
  have hz : ∀ (a : Oct), Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ (a : Oct), Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have h0s : ∀ (a : Oct), Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hmul_e0_conj : ∀ (p q : Oct), (Oct.mul p (Oct.conj q)).e0 = (Oct.mul (Oct.conj p) q).e0 := oct_mul_conj_e0_comm
  have hsmul_e0 : ∀ (k : Int) (p : Oct), (Oct.smul k p).e0 = k * p.e0 := fun _ _ => rfl
  have hsub_e0 : ∀ (p q : Oct), (Oct.sub p q).e0 = p.e0 - q.e0 := fun _ _ => rfl
  have h2z : ∀ (k : Int), 2 * k * 0 = 0 := by intro k; omega
  have h20 : (2 : Int) * 0 = 0 := rfl
  simp only [Albert.mul2, Albert.f1, Albert.adjoint]
  simp only [h2z, h20, Int.zero_add, Int.add_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0]
  simp only [oct_conj_sub, oct_conj_mul, oct_cc, oct_conj_smul,
             oct_mul_sub_l', oct_mul_sub_r', oct_mul_smul_l', oct_mul_smul_r',
             hsub_e0, hsmul_e0]
  have hA := oct_pol_mid_moufang X.u1 w X.u2 X.u3
  have hB := oct_jordan_4_identity w (Oct.conj X.u1) (Oct.conj X.u2) (Oct.conj X.u3)
  simp only [oct_cc] at hB
  have hr_wu2u3 : (Oct.mul (Oct.mul w X.u2) X.u3).e0 =
      (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 := by
    rw [oct_triple_re_conj_l]
  have hr_u2u3w : (Oct.mul (Oct.mul X.u2 X.u3) w).e0 =
      (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 := by
    rw [oct_mul_e0_comm (Oct.mul X.u2 X.u3) w, ← oct_re_associative, oct_triple_re_conj_l]
  have hr_u1w : (Oct.mul (Oct.conj w) X.u1).e0 = (Oct.mul X.u1 (Oct.conj w)).e0 := oct_mul_e0_comm _ _
  have hr_wu1 : (Oct.mul w (Oct.conj X.u1)).e0 = (Oct.mul X.u1 (Oct.conj w)).e0 := by
    rw [oct_mul_e0_comm, hmul_e0_conj]
  have hr_u1cw : (Oct.mul (Oct.conj X.u1) w).e0 = (Oct.mul X.u1 (Oct.conj w)).e0 :=
    (hmul_e0_conj _ _).symm
  have hP_u2w : (Oct.mul (Oct.mul w X.u2) (Oct.conj X.u2)) = Oct.smul (Oct.normSq X.u2) w :=
    oct_conj_mul_cancel_right w X.u2
  have hP_u3w : (Oct.mul (Oct.conj X.u3) (Oct.mul X.u3 w)) = Oct.smul (Oct.normSq X.u3) w :=
    oct_conj_mul_cancel_left X.u3 w
  simp only [hr_u2u3w, hr_u1w, hr_wu1, hr_u1cw, hP_u2w, hP_u3w]
  rw [hr_wu2u3] at hA
  clear hr_wu2u3 hr_u2u3w hr_u1w hr_wu1 hr_u1cw hP_u2w hP_u3w hz hzl hsc0 h0s hcz hze0 hmul_e0_conj hsmul_e0 hsub_e0 h2z h20
  generalize (Oct.mul (Oct.mul X.u1 X.u2) X.u3).e0 = D at hA hB
  generalize (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 = RV at hA hB ⊢
  generalize (Oct.mul X.u1 (Oct.conj w)).e0 = RU at hA hB ⊢
  generalize Oct.mul (Oct.mul w (Oct.mul (Oct.conj X.u1) (Oct.conj X.u3))) (Oct.conj X.u2) = T1 at hB ⊢
  generalize Oct.mul (Oct.conj X.u3) (Oct.mul (Oct.mul (Oct.conj X.u2) (Oct.conj X.u1)) w) = T2 at hB ⊢
  generalize Oct.mul (Oct.mul X.u1 X.u2) (Oct.mul X.u3 w) = S1 at hA ⊢
  generalize Oct.mul (Oct.mul w X.u2) (Oct.mul X.u3 X.u1) = S2 at hA ⊢
  generalize Oct.mul (Oct.conj X.u3) (Oct.conj X.u2) = V1 at hA hB ⊢
  generalize X.u1 = u1 at hA hB ⊢
  cases T1; cases T2; cases S1; cases S2; cases V1; cases u1; cases w
  simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq] at hA hB ⊢
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem albert_adjoint_assoc_f1_u2 (X : Albert) (w : Oct) :
    (Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.f1 w)) X).u2 =
      (Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.f1 w) X)).u2 := by
  have hz : ∀ (a : Oct), Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ (a : Oct), Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have h0s : ∀ (a : Oct), Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hmul_e0_conj : ∀ (p q : Oct), (Oct.mul p (Oct.conj q)).e0 = (Oct.mul (Oct.conj p) q).e0 := oct_mul_conj_e0_comm
  have hsmul_e0 : ∀ (k : Int) (p : Oct), (Oct.smul k p).e0 = k * p.e0 := fun _ _ => rfl
  have hsub_e0 : ∀ (p q : Oct), (Oct.sub p q).e0 = p.e0 - q.e0 := fun _ _ => rfl
  have h2z : ∀ (k : Int), 2 * k * 0 = 0 := by intro k; omega
  have h20 : (2 : Int) * 0 = 0 := rfl
  simp only [Albert.mul2, Albert.f1, Albert.adjoint]
  simp only [h2z, h20, Int.zero_add, Int.add_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0]
  simp only [oct_conj_sub, oct_conj_mul, oct_cc, oct_conj_smul,
             oct_mul_sub_l', oct_mul_sub_r', oct_mul_smul_l', oct_mul_smul_r',
             hsub_e0, hsmul_e0]
  have hM := oct_mid_moufang_norm X.u2 X.u3 w
  have hL := oct_left_moufang_norm (Oct.conj X.u1) w (Oct.conj X.u3)
  rw [oct_normSq_conj] at hL
  have hPol_a1 := oct_left_pol (Oct.conj w) (Oct.conj X.u1) X.u2
  simp only [oct_cc] at hPol_a1
  have hr2 : (Oct.mul (Oct.conj w) X.u1).e0 = (Oct.mul w (Oct.conj X.u1)).e0 :=
    (hmul_e0_conj _ _).symm
  have hr3 : (Oct.mul (Oct.conj X.u1) w).e0 = (Oct.mul w (Oct.conj X.u1)).e0 :=
    oct_mul_e0_comm _ _
  simp only [hL, hr2, hr3]
  rw [hr2] at hPol_a1
  clear hr2 hr3 hL hz hzl hsc0 h0s hcz hze0 hmul_e0_conj hsmul_e0 hsub_e0 h2z h20
  generalize (Oct.mul (Oct.mul X.u2 X.u3) w).e0 = R23 at hM ⊢
  generalize (Oct.mul w (Oct.conj X.u1)).e0 = R1 at hPol_a1 ⊢
  generalize Oct.mul (Oct.mul X.u2 X.u3) (Oct.mul w X.u2) = M1 at hM ⊢
  generalize Oct.mul (Oct.conj w) (Oct.conj X.u3) = W3 at hM ⊢
  generalize Oct.mul (Oct.conj X.u1) (Oct.conj X.u3) = U13
  generalize Oct.normSq X.u2 = N2 at hM ⊢
  generalize Oct.mul (Oct.conj w) (Oct.mul X.u1 X.u2) = P1 at hPol_a1 ⊢
  generalize Oct.mul (Oct.conj X.u1) (Oct.mul w X.u2) = P2 at hPol_a1 ⊢
  generalize X.u2 = u2 at hM hPol_a1 ⊢
  cases M1; cases W3; cases U13; cases P1; cases P2; cases u2
  simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq] at hM hPol_a1 ⊢
  rcases hM with ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩
  rcases hPol_a1 with ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩
  refine ⟨by clear m1 m2 m3 m4 m5 m6 m7 p1 p2 p3 p4 p5 p6 p7; grind,
          by clear m0 m2 m3 m4 m5 m6 m7 p0 p2 p3 p4 p5 p6 p7; grind,
          by clear m0 m1 m3 m4 m5 m6 m7 p0 p1 p3 p4 p5 p6 p7; grind,
          by clear m0 m1 m2 m4 m5 m6 m7 p0 p1 p2 p4 p5 p6 p7; grind,
          by clear m0 m1 m2 m3 m5 m6 m7 p0 p1 p2 p3 p5 p6 p7; grind,
          by clear m0 m1 m2 m3 m4 m6 m7 p0 p1 p2 p3 p4 p6 p7; grind,
          by clear m0 m1 m2 m3 m4 m5 m7 p0 p1 p2 p3 p4 p5 p7; grind,
          by clear m0 m1 m2 m3 m4 m5 m6 p0 p1 p2 p3 p4 p5 p6; grind⟩

private theorem albert_adjoint_assoc_f1_u3 (X : Albert) (w : Oct) :
    (Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.f1 w)) X).u3 =
      (Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.f1 w) X)).u3 := by
  have hz : ∀ (a : Oct), Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ (a : Oct), Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc0 : ∀ (k : Int), Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have h0s : ∀ (a : Oct), Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hmul_e0_conj : ∀ (p q : Oct), (Oct.mul p (Oct.conj q)).e0 = (Oct.mul (Oct.conj p) q).e0 := oct_mul_conj_e0_comm
  have hsmul_e0 : ∀ (k : Int) (p : Oct), (Oct.smul k p).e0 = k * p.e0 := fun _ _ => rfl
  have hsub_e0 : ∀ (p q : Oct), (Oct.sub p q).e0 = p.e0 - q.e0 := fun _ _ => rfl
  have h2z : ∀ (k : Int), 2 * k * 0 = 0 := by intro k; omega
  have h20 : (2 : Int) * 0 = 0 := rfl
  simp only [Albert.mul2, Albert.f1, Albert.adjoint]
  simp only [h2z, h20, Int.zero_add, Int.add_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0]
  simp only [oct_conj_sub, oct_conj_mul, oct_cc, oct_conj_smul,
             oct_mul_sub_l', oct_mul_sub_r', oct_mul_smul_l', oct_mul_smul_r',
             hsub_e0, hsmul_e0]
  have hM := oct_mid_moufang_norm X.u3 w X.u2
  have hR := oct_right_moufang_norm (Oct.conj X.u2) w (Oct.conj X.u1)
  rw [oct_normSq_conj] at hR
  have hPolU3 := oct_right_pol X.u3 (Oct.conj X.u1) (Oct.conj w)
  simp only [oct_cc] at hPolU3
  have hr3 : (Oct.mul w (Oct.conj X.u1)).e0 = (Oct.mul (Oct.conj X.u1) w).e0 :=
    oct_mul_e0_comm _ _
  have hr4 : (Oct.mul (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.conj w)).e0 =
      (Oct.mul (Oct.mul X.u3 w) X.u2).e0 := by
    rw [oct_triple_re_conj_l, oct_cc, oct_cc, oct_cc, oct_re_associative, oct_triple_re_cyclic, oct_triple_re_cyclic, ← oct_re_associative]
  have hr5 : (Oct.mul X.u1 (Oct.conj w)).e0 = (Oct.mul (Oct.conj X.u1) w).e0 :=
    hmul_e0_conj _ _
  simp only [hR, hr3, hr4, hr5]
  clear hr3 hr4 hr5 hR hz hzl hsc0 h0s hcz hze0 hmul_e0_conj hsmul_e0 hsub_e0 h2z h20
  generalize (Oct.mul (Oct.mul X.u3 w) X.u2).e0 = R32 at hM ⊢
  generalize (Oct.mul (Oct.conj X.u1) w).e0 = R1 at hPolU3 ⊢
  generalize Oct.mul (Oct.mul X.u3 w) (Oct.mul X.u2 X.u3) = M1 at hM ⊢
  generalize Oct.mul (Oct.conj X.u2) (Oct.conj w) = W2 at hM ⊢
  generalize Oct.mul (Oct.conj X.u2) (Oct.conj X.u1) = U21
  generalize Oct.normSq X.u3 = N3 at hM ⊢
  generalize Oct.mul (Oct.mul X.u3 X.u1) (Oct.conj w) = P1 at hPolU3 ⊢
  generalize Oct.mul (Oct.mul X.u3 w) (Oct.conj X.u1) = P2 at hPolU3 ⊢
  generalize X.u3 = u3 at hM hPolU3 ⊢
  cases M1; cases W2; cases U21; cases P1; cases P2; cases u3
  simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq] at hM hPolU3 ⊢
  rcases hM with ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩
  rcases hPolU3 with ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩
  refine ⟨by clear m1 m2 m3 m4 m5 m6 m7 p1 p2 p3 p4 p5 p6 p7; grind,
          by clear m0 m2 m3 m4 m5 m6 m7 p0 p2 p3 p4 p5 p6 p7; grind,
          by clear m0 m1 m3 m4 m5 m6 m7 p0 p1 p3 p4 p5 p6 p7; grind,
          by clear m0 m1 m2 m4 m5 m6 m7 p0 p1 p2 p4 p5 p6 p7; grind,
          by clear m0 m1 m2 m3 m5 m6 m7 p0 p1 p2 p3 p5 p6 p7; grind,
          by clear m0 m1 m2 m3 m4 m6 m7 p0 p1 p2 p3 p4 p6 p7; grind,
          by clear m0 m1 m2 m3 m4 m5 m7 p0 p1 p2 p3 p4 p5 p7; grind,
          by clear m0 m1 m2 m3 m4 m5 m6 p0 p1 p2 p3 p4 p5 p6; grind⟩

private theorem albert_adjoint_assoc_f1 (X : Albert) (w : Oct) :
    Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.f1 w)) X =
      Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.f1 w) X) := by
  have h1 := albert_adjoint_assoc_f1_a1 X w
  have h2 := albert_adjoint_assoc_f1_a2 X w
  have h3 := albert_adjoint_assoc_f1_a3 X w
  have h4 := albert_adjoint_assoc_f1_u1 X w
  have h5 := albert_adjoint_assoc_f1_u2 X w
  have h6 := albert_adjoint_assoc_f1_u3 X w
  cases hL : Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.f1 w)) X
  cases hR : Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.f1 w) X)
  rw [hL, hR] at h1 h2 h3 h4 h5 h6
  simp only at h1 h2 h3 h4 h5 h6
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

/-- Universal Degree-3 Adjoint Associator: `(X# ∘₂ Y) ∘₂ X = X# ∘₂ (Y ∘₂ X)` for ALL `X, Y ∈ J_3(O(Z))`. -/
theorem albert_adjoint_jordan_assoc (X Y : Albert) :
    Albert.mul2 (Albert.mul2 (Albert.adjoint X) Y) X =
      Albert.mul2 (Albert.adjoint X) (Albert.mul2 Y X) := by
  have hE1 : ∀ Z : Albert,
      Albert.mul2 (Albert.mul2 (Albert.adjoint Z) Albert.e1) Z =
        Albert.mul2 (Albert.adjoint Z) (Albert.mul2 Albert.e1 Z) := albert_adjoint_assoc_e1
  have hE2 : Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.cyc (Albert.cyc Albert.e1))) X =
      Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.cyc (Albert.cyc Albert.e1)) X) := by
    apply albert_cyc_inj
    simpa only [albert_cyc_mul2, albert_cyc_adjoint, albert_cyc3] using hE1 (Albert.cyc X)
  have hE3 : Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.cyc Albert.e1)) X =
      Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.cyc Albert.e1) X) := by
    apply albert_cyc_inj; apply albert_cyc_inj
    simpa only [albert_cyc_mul2, albert_cyc_adjoint, albert_cyc3] using hE1 (Albert.cyc (Albert.cyc X))
  have hF1 : ∀ (Z : Albert) (w : Oct),
      Albert.mul2 (Albert.mul2 (Albert.adjoint Z) (Albert.f1 w)) Z =
        Albert.mul2 (Albert.adjoint Z) (Albert.mul2 (Albert.f1 w) Z) := albert_adjoint_assoc_f1
  have hF2 : ∀ w : Oct,
      Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.cyc (Albert.cyc (Albert.f1 w)))) X =
        Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.cyc (Albert.cyc (Albert.f1 w))) X) := by
    intro w; apply albert_cyc_inj
    simpa only [albert_cyc_mul2, albert_cyc_adjoint, albert_cyc3] using hF1 (Albert.cyc X) w
  have hF3 : ∀ w : Oct,
      Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.cyc (Albert.f1 w))) X =
        Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.cyc (Albert.f1 w)) X) := by
    intro w; apply albert_cyc_inj; apply albert_cyc_inj
    simpa only [albert_cyc_mul2, albert_cyc_adjoint, albert_cyc3] using hF1 (Albert.cyc (Albert.cyc X)) w
  have hdecomp : Y =
      Albert.add
        (Albert.add (Albert.add (Albert.smul Y.a1 Albert.e1)
                                (Albert.smul Y.a2 (Albert.cyc (Albert.cyc Albert.e1))))
                    (Albert.smul Y.a3 (Albert.cyc Albert.e1)))
        (Albert.add (Albert.add (Albert.f1 Y.u1) (Albert.cyc (Albert.cyc (Albert.f1 Y.u2))))
                    (Albert.cyc (Albert.f1 Y.u3))) := by
    cases Y with | mk b1 b2 b3 v1 v2 v3 =>
    cases v1; cases v2; cases v3
    simp [Albert.add, Albert.smul, Albert.e1, Albert.f1, Albert.cyc, Oct.add, Oct.smul, Oct.zero]
  have hadd : ∀ A B : Albert,
      (Albert.mul2 (Albert.mul2 (Albert.adjoint X) A) X = Albert.mul2 (Albert.adjoint X) (Albert.mul2 A X)) →
      (Albert.mul2 (Albert.mul2 (Albert.adjoint X) B) X = Albert.mul2 (Albert.adjoint X) (Albert.mul2 B X)) →
      (Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.add A B)) X =
       Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.add A B) X)) := by
    intro A B hA hB
    rw [albert_mul2_add_right, albert_mul2_add_left, albert_mul2_add_left, albert_mul2_add_right, hA, hB]
  have hsmul : ∀ (k : Int) (A : Albert),
      (Albert.mul2 (Albert.mul2 (Albert.adjoint X) A) X = Albert.mul2 (Albert.adjoint X) (Albert.mul2 A X)) →
      (Albert.mul2 (Albert.mul2 (Albert.adjoint X) (Albert.smul k A)) X =
       Albert.mul2 (Albert.adjoint X) (Albert.mul2 (Albert.smul k A) X)) := by
    intro k A hA
    rw [albert_mul2_smul_right, albert_mul2_smul_left, albert_mul2_smul_left, albert_mul2_smul_right, hA]
  rw [hdecomp]
  exact hadd _ _ (hadd _ _ (hadd _ _ (hsmul _ _ (hE1 X)) (hsmul _ _ hE2)) (hsmul _ _ hE3))
                 (hadd _ _ (hadd _ _ (hF1 X Y.u1) (hF2 Y.u2)) (hF3 Y.u3))

/-- **Universal 27-Dimensional Exceptional Albert Jordan Identity (`QM-020`):**
    For EVERY `X, Y ∈ J_3(O(Z))`:
    `((X ∘₂ X) ∘₂ Y) ∘₂ X = (X ∘₂ X) ∘₂ (Y ∘₂ X)` identically across all 27 components!
    Proves unconditionally that `(J_3(O(Z)), ∘₂)` is a true (non-associative) Jordan algebra! -/
theorem albert_universal_jordan_identity (X Y : Albert) :
    Albert.mul2 (Albert.mul2 (Albert.mul2 X X) Y) X =
      Albert.mul2 (Albert.mul2 X X) (Albert.mul2 Y X) := by
  have hq := albert_two_adjoint_eq_quad X
  have hX2 : Albert.mul2 X X =
      Albert.add (Albert.smul 2 (Albert.adjoint X))
        (Albert.add (Albert.smul (2 * Albert.trace X) X)
                    (Albert.smul (-2 * Albert.quadFormS X) Albert.id)) := by
    cases hX : Albert.mul2 X X with | mk m1 m2 m3 mu1 mu2 mu3 =>
    cases hA : Albert.adjoint X with | mk a1 a2 a3 au1 au2 au3 =>
    cases X with | mk x1 x2 x3 xu1 xu2 xu3 =>
    rw [hX, hA] at hq
    simp only [Albert.add, Albert.smul, Albert.id, Albert.mk.injEq] at hq ⊢
    rcases hq with ⟨h1, h2, h3, hu1, hu2, hu3⟩
    have ho : ∀ (t s : Int) (A M X0 : Oct),
        Oct.smul 2 A = Oct.add M (Oct.add (Oct.smul (-2 * t) X0) (Oct.smul (2 * s) Oct.zero)) →
        M = Oct.add (Oct.smul 2 A) (Oct.add (Oct.smul (2 * t) X0) (Oct.smul (-2 * s) Oct.zero)) := by
      intro t s A M X0 h; cases A; cases M; cases X0
      simp only [Oct.add, Oct.smul, Oct.zero, Oct.mk.injEq] at h ⊢
      refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
    exact ⟨by grind, by grind, by grind, ho _ _ _ _ _ hu1, ho _ _ _ _ _ hu2, ho _ _ _ _ _ hu3⟩
  rw [hX2]
  simp only [albert_mul2_add_left, albert_mul2_smul_left]
  have h1 : Albert.mul2 (Albert.mul2 (Albert.adjoint X) Y) X =
      Albert.mul2 (Albert.adjoint X) (Albert.mul2 Y X) := albert_adjoint_jordan_assoc X Y
  have h2 : Albert.mul2 (Albert.mul2 X Y) X = Albert.mul2 X (Albert.mul2 Y X) := by
    rw [albert_mul2_comm (Albert.mul2 X Y) X, albert_mul2_comm X Y]
  have h3 : Albert.mul2 (Albert.mul2 Albert.id Y) X = Albert.mul2 Albert.id (Albert.mul2 Y X) := by
    rw [albert_mul2_comm Albert.id Y, albert_mul2_id_right, albert_mul2_smul_left,
        albert_mul2_comm Albert.id _, albert_mul2_id_right]
  rw [h1, h2, h3]

-- ============================================================================
-- UNIVERSAL PEIRCE PRIMITIVITY OF RANK-1 ELEMENTS P(u, v)
-- 2 * (P ∘₂ (P ∘₂ X)) - (P ∘₂ P) ∘₂ X = 2 * Tr(P ∘₂ X) * P  (Peirce-1 space = span{P})
-- ============================================================================

private theorem albert_op2_peirce_basis (u v : Oct) (X : Albert)
    (h1 : let P := op2Point u v
          Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P X))) (Albert.mul2 (Albert.mul2 P P) X) =
          Albert.smul (2 * Albert.trace (Albert.mul2 P X)) P) :
    let P := op2Point u v
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P X))) (Albert.mul2 (Albert.mul2 P P) X) =
    Albert.smul (2 * Albert.trace (Albert.mul2 P X)) P := h1

private theorem albert_op2_peirce_e1 (u v : Oct) :
    let P := op2Point u v
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P Albert.e1))) (Albert.mul2 (Albert.mul2 P P) Albert.e1) =
    Albert.smul (2 * Albert.trace (Albert.mul2 P Albert.e1)) P := by
  dsimp only
  rw [(albert_op2_primitive_idempotent u v).2.2, albert_mul2_smul_left]
  have hsc0 : ∀ k : Int, Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have hz : ∀ a : Oct, Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ a : Oct, Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc1 : ∀ a : Oct, Oct.smul 1 a = a := by intro a; cases a; simp [Oct.smul]
  have h0s : ∀ a : Oct, Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hn_e0_r : ∀ p : Oct, (Oct.mul p (Oct.conj p)).e0 = Oct.normSq p := by
    intro p; cases p; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn_e0_l : ∀ p : Oct, (Oct.mul (Oct.conj p) p).e0 = Oct.normSq p := by
    intro p; cases p; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  simp only [op2Point, Albert.mul2, Albert.e1, Albert.sub, Albert.smul, Albert.trace,
             Int.zero_add, Int.add_zero, Int.mul_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, hsc1, h0s, hz, hzl, hze0,
             hn_e0_r, hn_e0_l, oct_cc, oct_conj_mul,
             oct_conj_mul_cancel_right, oct_mul_conj_cancel_left]
  congr 1
  · grind
  · grind
  · grind
  · generalize Oct.mul (Oct.conj u) v = uv; cases uv; simp [Oct.add, Oct.sub, Oct.smul, Oct.zero]; grind
  · cases v; simp [Oct.conj, Oct.add, Oct.sub, Oct.smul]; grind
  · cases u; simp [Oct.add, Oct.sub, Oct.smul]; grind

private theorem albert_op2_peirce_e2 (u v : Oct) :
    let P := op2Point u v
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P (Albert.cyc (Albert.cyc Albert.e1)))))
               (Albert.mul2 (Albert.mul2 P P) (Albert.cyc (Albert.cyc Albert.e1))) =
    Albert.smul (2 * Albert.trace (Albert.mul2 P (Albert.cyc (Albert.cyc Albert.e1)))) P := by
  dsimp only
  rw [(albert_op2_primitive_idempotent u v).2.2, albert_mul2_smul_left]
  have hsc0 : ∀ k : Int, Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have hz : ∀ a : Oct, Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ a : Oct, Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc1 : ∀ a : Oct, Oct.smul 1 a = a := by intro a; cases a; simp [Oct.smul]
  have h0s : ∀ a : Oct, Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hn_e0_r : ∀ p : Oct, (Oct.mul p (Oct.conj p)).e0 = Oct.normSq p := by
    intro p; cases p; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn_e0_l : ∀ p : Oct, (Oct.mul (Oct.conj p) p).e0 = Oct.normSq p := by
    intro p; cases p; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hnorm_uv : (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.mul (Oct.conj v) u)).e0 = Oct.normSq u * Oct.normSq v := by
    have hc : Oct.mul (Oct.conj v) u = Oct.conj (Oct.mul (Oct.conj u) v) := by rw [oct_conj_mul, oct_cc]
    rw [hc, hn_e0_r, oct_degen_graves_eight_square, oct_normSq_conj]
  have hnorm_vu : (Oct.mul (Oct.mul (Oct.conj v) u) (Oct.mul (Oct.conj u) v)).e0 = Oct.normSq u * Oct.normSq v := by
    rw [oct_mul_e0_comm]; exact hnorm_uv
  simp only [op2Point, Albert.mul2, Albert.cyc, Albert.e1, Albert.sub, Albert.smul, Albert.trace,
             Int.zero_add, Int.add_zero, Int.mul_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, hsc1, h0s, hz, hzl, hze0,
             hn_e0_r, hn_e0_l, oct_cc, oct_conj_mul,
             hnorm_uv, hnorm_vu,
             oct_conj_mul_cancel_right, oct_mul_conj_cancel_left]
  congr 1
  · grind
  · grind
  · grind
  · generalize Oct.mul (Oct.conj u) v = uv; cases uv; simp [Oct.add, Oct.sub, Oct.smul]; grind
  · cases v; simp [Oct.conj, Oct.add, Oct.sub, Oct.smul, Oct.zero]; grind
  · cases u; simp [Oct.add, Oct.sub, Oct.smul]; grind

private theorem albert_op2_peirce_e3 (u v : Oct) :
    let P := op2Point u v
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P (Albert.cyc Albert.e1))))
               (Albert.mul2 (Albert.mul2 P P) (Albert.cyc Albert.e1)) =
    Albert.smul (2 * Albert.trace (Albert.mul2 P (Albert.cyc Albert.e1))) P := by
  dsimp only
  rw [(albert_op2_primitive_idempotent u v).2.2, albert_mul2_smul_left]
  have hsc0 : ∀ k : Int, Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have hz : ∀ a : Oct, Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ a : Oct, Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hsc1 : ∀ a : Oct, Oct.smul 1 a = a := by intro a; cases a; simp [Oct.smul]
  have h0s : ∀ a : Oct, Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hn_e0_r : ∀ p : Oct, (Oct.mul p (Oct.conj p)).e0 = Oct.normSq p := by
    intro p; cases p; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hn_e0_l : ∀ p : Oct, (Oct.mul (Oct.conj p) p).e0 = Oct.normSq p := by
    intro p; cases p; simp [Oct.mul, Oct.conj, Oct.normSq]; grind
  have hnorm_uv : (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.mul (Oct.conj v) u)).e0 = Oct.normSq u * Oct.normSq v := by
    have hc : Oct.mul (Oct.conj v) u = Oct.conj (Oct.mul (Oct.conj u) v) := by rw [oct_conj_mul, oct_cc]
    rw [hc, hn_e0_r, oct_degen_graves_eight_square, oct_normSq_conj]
  have hnorm_vu : (Oct.mul (Oct.mul (Oct.conj v) u) (Oct.mul (Oct.conj u) v)).e0 = Oct.normSq u * Oct.normSq v := by
    rw [oct_mul_e0_comm]; exact hnorm_uv
  simp only [op2Point, Albert.mul2, Albert.cyc, Albert.e1, Albert.sub, Albert.smul, Albert.trace,
             Int.zero_add, Int.add_zero, Int.mul_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, hsc1, h0s, hz, hzl, hze0,
             hn_e0_r, hn_e0_l, oct_cc, oct_conj_mul,
             hnorm_uv, hnorm_vu,
             oct_conj_mul_cancel_right, oct_mul_conj_cancel_left]
  congr 1
  · grind
  · grind
  · grind
  · generalize Oct.mul (Oct.conj u) v = uv; cases uv; simp [Oct.add, Oct.sub, Oct.smul]; grind
  · cases v; simp [Oct.conj, Oct.add, Oct.sub, Oct.smul]; grind
  · cases u; simp [Oct.add, Oct.sub, Oct.smul, Oct.zero]; grind

private theorem albert_op2_peirce_f1 (u v w : Oct) :
    let P := op2Point u v
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P (Albert.f1 w))))
               (Albert.mul2 (Albert.mul2 P P) (Albert.f1 w)) =
    Albert.smul (2 * Albert.trace (Albert.mul2 P (Albert.f1 w))) P := by
  dsimp only
  rw [(albert_op2_primitive_idempotent u v).2.2, albert_mul2_smul_left]
  have hsc0 : ∀ k : Int, Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have hz : ∀ a : Oct, Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ a : Oct, Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have h0s : ∀ a : Oct, Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hsmul_e0 : ∀ (k : Int) (p : Oct), (Oct.smul k p).e0 = k * p.e0 := fun _ _ => rfl
  simp only [op2Point, Albert.mul2, Albert.f1, Albert.sub, Albert.smul, Albert.trace,
             Int.zero_add, Int.add_zero, Int.mul_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0,
             oct_conj_mul, oct_cc, oct_conj_smul, oct_mul_smul_l', oct_mul_smul_r',
             hsmul_e0,
             oct_conj_mul_cancel_left, oct_mul_conj_cancel_right]
  have hr1 : (Oct.mul (Oct.mul (Oct.conj v) u) w).e0 = (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.conj w)).e0 := by
    have hc : (Oct.mul (Oct.mul (Oct.conj v) u) w).e0 = (Oct.mul (Oct.conj (Oct.mul (Oct.conj u) v)) w).e0 := by
      rw [oct_conj_mul, oct_cc]
    rw [hc]; exact (oct_mul_conj_e0_comm _ _).symm
  have hr2 : (Oct.mul u (Oct.mul w (Oct.conj v))).e0 = (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.conj w)).e0 := by
    rw [← oct_re_associative, oct_triple_re_conj_l, oct_cc,
        oct_re_associative, oct_triple_re_cyclic, oct_triple_re_cyclic, ← oct_re_associative]
  have hr3 : (Oct.mul v (Oct.mul (Oct.conj w) (Oct.conj u))).e0 = (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.conj w)).e0 := by
    rw [oct_triple_re_cyclic, oct_triple_re_cyclic, ← oct_re_associative]
  have hr4 : (Oct.mul (Oct.conj u) (Oct.mul v (Oct.conj w))).e0 = (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.conj w)).e0 :=
    (oct_re_associative _ _ _).symm
  have hr5 : (Oct.mul (Oct.conj v) (Oct.mul u w)).e0 = (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.conj w)).e0 := by
    rw [← oct_re_associative, hr1]
  have hr6 : (Oct.mul (Oct.mul u w) (Oct.conj v)).e0 = (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.conj w)).e0 := by
    rw [oct_re_associative]; exact hr2
  have hM2 := oct_mid_moufang_norm (Oct.conj v) u w
  rw [oct_normSq_conj, hr1] at hM2
  have hM3 := oct_mid_moufang_norm u w (Oct.conj v)
  rw [oct_cc, hr6] at hM3
  rw [hr1, hr2, hr3, hr4, hr5]
  clear hr1 hr2 hr3 hr4 hr5 hr6 hsc0 hz hzl h0s hcz hze0 hsmul_e0
  congr 1
  · grind
  · grind
  · grind
  · generalize Oct.mul (Oct.conj u) v = uv
    cases uv; cases w; simp [Oct.add, Oct.sub, Oct.smul]; grind
  · generalize (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.conj w)).e0 = R at hM2 ⊢
    generalize Oct.mul (Oct.mul (Oct.conj v) u) (Oct.mul w (Oct.conj v)) = P2 at hM2 ⊢
    generalize Oct.mul (Oct.conj w) (Oct.conj u) = WU at hM2 ⊢
    generalize Oct.conj v = vc at hM2 ⊢
    cases P2; cases WU; cases vc
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq] at hM2 ⊢
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.conj w)).e0 = R at hM3 ⊢
    generalize Oct.mul (Oct.mul u w) (Oct.mul (Oct.conj v) u) = P3 at hM3 ⊢
    generalize Oct.mul v (Oct.conj w) = VW at hM3 ⊢
    cases P3; cases VW; cases u
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq] at hM3 ⊢
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem albert_op2_peirce_f2 (u v w : Oct) :
    let P := op2Point u v
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P (Albert.cyc (Albert.cyc (Albert.f1 w))))))
               (Albert.mul2 (Albert.mul2 P P) (Albert.cyc (Albert.cyc (Albert.f1 w)))) =
    Albert.smul (2 * Albert.trace (Albert.mul2 P (Albert.cyc (Albert.cyc (Albert.f1 w))))) P := by
  dsimp only
  rw [(albert_op2_primitive_idempotent u v).2.2, albert_mul2_smul_left]
  have hsc0 : ∀ k : Int, Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have hz : ∀ a : Oct, Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ a : Oct, Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have h0s : ∀ a : Oct, Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hsmul_e0 : ∀ (k : Int) (p : Oct), (Oct.smul k p).e0 = k * p.e0 := fun _ _ => rfl
  have hmul_smul_e0_l : ∀ (k : Int) (p q : Oct), (Oct.mul (Oct.smul k p) q).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; rw [oct_mul_smul_l']; rfl
  have hmul_smul_e0_r : ∀ (k : Int) (p q : Oct), (Oct.mul p (Oct.smul k q)).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; rw [oct_mul_smul_r']; rfl
  simp only [op2Point, Albert.mul2, Albert.cyc, Albert.f1, Albert.sub, Albert.smul, Albert.trace,
             Int.zero_add, Int.add_zero, Int.mul_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0,
             oct_conj_mul, oct_cc, oct_conj_smul, oct_mul_smul_l', oct_mul_smul_r',
             hsmul_e0,
             oct_conj_mul_cancel_right]
  have hr1 : (Oct.mul (Oct.conj v) (Oct.conj w)).e0 = (Oct.mul v w).e0 := by
    have hc : (Oct.mul (Oct.conj v) (Oct.conj w)).e0 = (Oct.conj (Oct.mul w v)).e0 := by rw [oct_conj_mul]
    rw [hc]; change (Oct.mul w v).e0 = (Oct.mul v w).e0; exact oct_mul_e0_comm w v
  have hr2 : (Oct.mul u (Oct.mul (Oct.mul (Oct.conj u) v) w)).e0 = Oct.normSq u * (Oct.mul v w).e0 := by
    rw [← oct_re_associative, oct_mul_conj_cancel_left, hmul_smul_e0_l]
  have hr3 : (Oct.mul (Oct.conj u) (Oct.mul (Oct.conj w) (Oct.mul (Oct.conj v) u))).e0 =
      Oct.normSq u * (Oct.mul v w).e0 := by
    rw [oct_triple_re_cyclic, oct_triple_re_cyclic, ← oct_re_associative,
        oct_conj_mul_cancel_right, hmul_smul_e0_l, hr1]
  have hr4 : (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.mul w u)).e0 = Oct.normSq u * (Oct.mul v w).e0 := by
    rw [oct_triple_re_cyclic, oct_mul_conj_cancel_left, hmul_smul_e0_r, oct_mul_e0_comm]
  have hr5 : (Oct.mul (Oct.mul (Oct.conj v) u) (Oct.mul (Oct.conj u) (Oct.conj w))).e0 =
      Oct.normSq u * (Oct.mul v w).e0 := by
    rw [← oct_re_associative, oct_conj_mul_cancel_right, hmul_smul_e0_l, hr1]
  have hNuv : Oct.mul (Oct.mul (Oct.conj v) u) (Oct.mul (Oct.mul (Oct.conj u) v) w) =
      Oct.smul (Oct.normSq u * Oct.normSq v) w := by
    have hc : Oct.mul (Oct.conj v) u = Oct.conj (Oct.mul (Oct.conj u) v) := by rw [oct_conj_mul, oct_cc]
    rw [hc, oct_conj_mul_cancel_left, oct_degen_graves_eight_square, oct_normSq_conj]
  have hR1 := oct_right_moufang_norm (Oct.conj u) w v
  have hPol3 := oct_left_pol v (Oct.conj w) u
  simp only [oct_cc] at hPol3
  rw [hr1, hr2, hr3, hr4, hr5, hNuv, hR1]
  clear hr1 hr2 hr3 hr4 hr5 hNuv hR1
  congr 1
  · grind
  · grind
  · grind
  · generalize Oct.mul (Oct.conj u) v = uv
    generalize Oct.mul (Oct.conj u) (Oct.conj w) = uw
    cases uv; cases uw; simp [Oct.add, Oct.sub, Oct.smul]; grind
  · cases Oct.conj v; cases w; simp [Oct.add, Oct.sub, Oct.smul]; grind
  · generalize (Oct.mul v w).e0 = R at hPol3 ⊢
    generalize Oct.mul v (Oct.mul w u) = P1 at hPol3 ⊢
    generalize Oct.mul (Oct.conj w) (Oct.mul (Oct.conj v) u) = P2 at hPol3 ⊢
    cases P1; cases P2; cases u
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq] at hPol3 ⊢
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem albert_op2_peirce_f3 (u v w : Oct) :
    let P := op2Point u v
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P (Albert.cyc (Albert.f1 w)))))
               (Albert.mul2 (Albert.mul2 P P) (Albert.cyc (Albert.f1 w))) =
    Albert.smul (2 * Albert.trace (Albert.mul2 P (Albert.cyc (Albert.f1 w)))) P := by
  dsimp only
  rw [(albert_op2_primitive_idempotent u v).2.2, albert_mul2_smul_left]
  have hsc0 : ∀ k : Int, Oct.smul k Oct.zero = Oct.zero := by intro k; simp [Oct.smul, Oct.zero]
  have hz : ∀ a : Oct, Oct.add a Oct.zero = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have hzl : ∀ a : Oct, Oct.add Oct.zero a = a := by intro a; cases a; simp [Oct.add, Oct.zero]
  have h0s : ∀ a : Oct, Oct.smul 0 a = Oct.zero := by intro a; cases a; simp [Oct.smul, Oct.zero]
  have hcz : Oct.conj Oct.zero = Oct.zero := rfl
  have hze0 : Oct.zero.e0 = 0 := rfl
  have hsmul_e0 : ∀ (k : Int) (p : Oct), (Oct.smul k p).e0 = k * p.e0 := fun _ _ => rfl
  have hmul_smul_e0_l : ∀ (k : Int) (p q : Oct), (Oct.mul (Oct.smul k p) q).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; rw [oct_mul_smul_l']; rfl
  have hmul_smul_e0_r : ∀ (k : Int) (p q : Oct), (Oct.mul p (Oct.smul k q)).e0 = k * (Oct.mul p q).e0 := by
    intro k p q; rw [oct_mul_smul_r']; rfl
  simp only [op2Point, Albert.mul2, Albert.cyc, Albert.f1, Albert.sub, Albert.smul, Albert.trace,
             Int.zero_add, Int.add_zero, Int.mul_zero,
             hcz, oct_mul_zero_l', oct_mul_zero_r', hsc0, h0s, hz, hzl, hze0,
             oct_conj_mul, oct_cc, oct_conj_smul, oct_mul_smul_l', oct_mul_smul_r',
             hsmul_e0,
             oct_mul_conj_cancel_left]
  have hr1 : (Oct.mul (Oct.conj u) w).e0 = (Oct.mul u (Oct.conj w)).e0 :=
    (oct_mul_conj_e0_comm u w).symm
  have hr2 : (Oct.mul v (Oct.mul (Oct.mul (Oct.conj v) u) (Oct.conj w))).e0 =
      Oct.normSq v * (Oct.mul u (Oct.conj w)).e0 := by
    rw [← oct_re_associative, oct_mul_conj_cancel_left, hmul_smul_e0_l]
  have hr3 : (Oct.mul (Oct.mul (Oct.conj u) v) (Oct.mul (Oct.conj v) w)).e0 =
      Oct.normSq v * (Oct.mul u (Oct.conj w)).e0 := by
    rw [← oct_re_associative, oct_conj_mul_cancel_right, hmul_smul_e0_l, hr1]
  have hr4 : (Oct.mul (Oct.conj v) (Oct.mul w (Oct.mul (Oct.conj u) v))).e0 =
      Oct.normSq v * (Oct.mul u (Oct.conj w)).e0 := by
    rw [oct_triple_re_cyclic, oct_triple_re_cyclic, ← oct_re_associative,
        oct_conj_mul_cancel_right, hmul_smul_e0_l, hr1]
  have hr5 : (Oct.mul (Oct.mul (Oct.conj v) u) (Oct.mul (Oct.conj w) v)).e0 =
      Oct.normSq v * (Oct.mul u (Oct.conj w)).e0 := by
    rw [oct_triple_re_cyclic, oct_mul_conj_cancel_left, hmul_smul_e0_r, oct_mul_e0_comm]
  have hNuv : Oct.mul (Oct.mul w (Oct.mul (Oct.conj u) v)) (Oct.mul (Oct.conj v) u) =
      Oct.smul (Oct.normSq u * Oct.normSq v) w := by
    have hc : Oct.mul (Oct.conj v) u = Oct.conj (Oct.mul (Oct.conj u) v) := by rw [oct_conj_mul, oct_cc]
    rw [hc, oct_conj_mul_cancel_right, oct_degen_graves_eight_square, oct_normSq_conj]
  have hL1 := oct_left_moufang_norm (Oct.conj u) w v
  rw [oct_normSq_conj] at hL1
  have hrL1 : (Oct.mul w (Oct.conj u)).e0 = (Oct.mul u (Oct.conj w)).e0 := by
    rw [oct_mul_e0_comm]; exact hr1
  rw [hrL1] at hL1
  have hPol2 := oct_right_pol (Oct.conj v) (Oct.conj u) (Oct.conj w)
  simp only [oct_cc] at hPol2
  rw [hr1] at hPol2
  rw [hr1, hr2, hr3, hr4, hr5, hNuv, hL1]
  clear hr1 hr2 hr3 hr4 hr5 hNuv hL1 hrL1
  congr 1
  · grind
  · grind
  · grind
  · generalize Oct.mul (Oct.conj u) v = uv
    generalize Oct.mul (Oct.conj w) v = wv
    cases uv; cases wv; simp [Oct.add, Oct.sub, Oct.smul]; grind
  · generalize (Oct.mul u (Oct.conj w)).e0 = R at hPol2 ⊢
    generalize Oct.mul (Oct.mul (Oct.conj v) u) (Oct.conj w) = P1 at hPol2 ⊢
    generalize Oct.mul (Oct.mul (Oct.conj v) w) (Oct.conj u) = P2 at hPol2 ⊢
    generalize Oct.conj v = vc at hPol2 ⊢
    cases P1; cases P2; cases vc
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq] at hPol2 ⊢
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · cases u; cases w; simp [Oct.add, Oct.sub, Oct.smul]; grind

/-- **Universal Peirce Primitivity of Rank-1 Idempotents `P(u, v) ∈ J_3(O(Z))`:**
    For EVERY `u, v : Oct` and EVERY `X ∈ J_3(O(Z))`, the Peirce-1 quadratic operator
    `U_P(X) = 2 * P ∘₂ (P ∘₂ X) - (P ∘₂ P) ∘₂ X` collapses the entire 27-dimensional Albert algebra
    onto the 1-dimensional span of `P(u, v)`:
    `2 * (P ∘₂ (P ∘₂ X)) - (P ∘₂ P) ∘₂ X = 2 * Tr(P ∘₂ X) * P`!
    Together with `albert_op2_primitive_idempotent`, this proves `P(u, v)` is algebraically
    primitive (its Peirce-1 eigenspace is 1-dimensional) for all octonion pairs `(u, v)`. -/
theorem albert_op2_peirce_primitivity (u v : Oct) (X : Albert) :
    let P := op2Point u v
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P X))) (Albert.mul2 (Albert.mul2 P P) X) =
      Albert.smul (2 * Albert.trace (Albert.mul2 P X)) P := by
  dsimp only
  let P := op2Point u v
  change Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P X))) (Albert.mul2 (Albert.mul2 P P) X) =
    Albert.smul (2 * Albert.trace (Albert.mul2 P X)) P
  have hdecomp : X =
      Albert.add
        (Albert.add (Albert.add (Albert.smul X.a1 Albert.e1)
                                (Albert.smul X.a2 (Albert.cyc (Albert.cyc Albert.e1))))
                    (Albert.smul X.a3 (Albert.cyc Albert.e1)))
        (Albert.add (Albert.add (Albert.f1 X.u1) (Albert.cyc (Albert.cyc (Albert.f1 X.u2))))
                    (Albert.cyc (Albert.f1 X.u3))) := by
    cases X with | mk b1 b2 b3 v1 v2 v3 =>
    cases v1; cases v2; cases v3
    simp [Albert.add, Albert.smul, Albert.e1, Albert.f1, Albert.cyc, Oct.add, Oct.smul, Oct.zero]
  have hadd : ∀ A B : Albert,
      (Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P A))) (Albert.mul2 (Albert.mul2 P P) A) =
       Albert.smul (2 * Albert.trace (Albert.mul2 P A)) P) →
      (Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P B))) (Albert.mul2 (Albert.mul2 P P) B) =
       Albert.smul (2 * Albert.trace (Albert.mul2 P B)) P) →
      (Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P (Albert.add A B))))
                  (Albert.mul2 (Albert.mul2 P P) (Albert.add A B)) =
       Albert.smul (2 * Albert.trace (Albert.mul2 P (Albert.add A B))) P) := by
    intro A B hA hB
    have hsub_add : ∀ x1 x2 y1 y2 : Albert,
        Albert.sub (Albert.add x1 x2) (Albert.add y1 y2) = Albert.add (Albert.sub x1 y1) (Albert.sub x2 y2) := by
      rintro ⟨a1,a2,a3,u1,u2,u3⟩ ⟨b1,b2,b3,v1,v2,v3⟩ ⟨c1,c2,c3,w1,w2,w3⟩ ⟨d1,d2,d3,z1,z2,z3⟩
      simp only [Albert.add, Albert.sub, Albert.mk.injEq]
      refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
      · cases u1; cases v1; cases w1; cases z1; simp [Oct.add, Oct.sub]; grind
      · cases u2; cases v2; cases w2; cases z2; simp [Oct.add, Oct.sub]; grind
      · cases u3; cases v3; cases w3; cases z3; simp [Oct.add, Oct.sub]; grind
    have hsmul_add : ∀ (k : Int) (x y : Albert),
        Albert.smul k (Albert.add x y) = Albert.add (Albert.smul k x) (Albert.smul k y) := by
      rintro k ⟨a1,a2,a3,u1,u2,u3⟩ ⟨b1,b2,b3,v1,v2,v3⟩
      simp only [Albert.add, Albert.smul, Albert.mk.injEq]
      refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
      · cases u1; cases v1; simp [Oct.add, Oct.smul]; grind
      · cases u2; cases v2; simp [Oct.add, Oct.smul]; grind
      · cases u3; cases v3; simp [Oct.add, Oct.smul]; grind
    have hsmul_add_s : ∀ (k1 k2 : Int) (x : Albert),
        Albert.smul (k1 + k2) x = Albert.add (Albert.smul k1 x) (Albert.smul k2 x) := by
      rintro k1 k2 ⟨a1,a2,a3,u1,u2,u3⟩
      simp only [Albert.add, Albert.smul, Albert.mk.injEq]
      refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
      · cases u1; simp [Oct.add, Oct.smul]; grind
      · cases u2; simp [Oct.add, Oct.smul]; grind
      · cases u3; simp [Oct.add, Oct.smul]; grind
    have htr_add : ∀ x y : Albert, Albert.trace (Albert.add x y) = Albert.trace x + Albert.trace y := by
      intro x y; cases x; cases y; simp [Albert.trace, Albert.add]; grind
    rw [albert_mul2_add_right, albert_mul2_add_right, albert_mul2_add_right,
        hsmul_add, hsub_add, hA, hB, htr_add, Int.mul_add, hsmul_add_s]
  have hsmul : ∀ (k : Int) (A : Albert),
      (Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P A))) (Albert.mul2 (Albert.mul2 P P) A) =
       Albert.smul (2 * Albert.trace (Albert.mul2 P A)) P) →
      (Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P (Albert.smul k A))))
                  (Albert.mul2 (Albert.mul2 P P) (Albert.smul k A)) =
       Albert.smul (2 * Albert.trace (Albert.mul2 P (Albert.smul k A))) P) := by
    intro k A hA
    have hsub_smul : ∀ (c : Int) (x y : Albert),
        Albert.sub (Albert.smul c x) (Albert.smul c y) = Albert.smul c (Albert.sub x y) := by
      rintro c ⟨a1,a2,a3,u1,u2,u3⟩ ⟨b1,b2,b3,v1,v2,v3⟩
      simp only [Albert.sub, Albert.smul, Albert.mk.injEq]
      refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
      · cases u1; cases v1; simp [Oct.sub, Oct.smul]; grind
      · cases u2; cases v2; simp [Oct.sub, Oct.smul]; grind
      · cases u3; cases v3; simp [Oct.sub, Oct.smul]; grind
    have hsmul_assoc : ∀ (c d : Int) (x : Albert),
        Albert.smul c (Albert.smul d x) = Albert.smul (c * d) x := by
      rintro c d ⟨a1,a2,a3,u1,u2,u3⟩
      simp only [Albert.smul, Albert.mk.injEq]
      refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
      · cases u1; simp [Oct.smul]; grind
      · cases u2; simp [Oct.smul]; grind
      · cases u3; simp [Oct.smul]; grind
    have htr_smul : ∀ (c : Int) (x : Albert), Albert.trace (Albert.smul c x) = c * Albert.trace x := by
      intro c x; cases x; simp [Albert.trace, Albert.smul]; grind
    rw [albert_mul2_smul_right, albert_mul2_smul_right, albert_mul2_smul_right,
        hsmul_assoc, Int.mul_comm 2 k, ← hsmul_assoc, hsub_smul, hA, hsmul_assoc, htr_smul]
    congr 1; grind
  rw [hdecomp]
  exact hadd _ _
    (hadd _ _ (hadd _ _ (hsmul _ _ (albert_op2_peirce_e1 u v))
                        (hsmul _ _ (albert_op2_peirce_e2 u v)))
              (hsmul _ _ (albert_op2_peirce_e3 u v)))
    (hadd _ _ (hadd _ _ (albert_op2_peirce_f1 u v X.u1)
                        (albert_op2_peirce_f2 u v X.u2))
              (albert_op2_peirce_f3 u v X.u3))

end

end Octonionica.AlbertJordan
