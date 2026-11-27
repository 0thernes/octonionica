module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec
public import OctonionicaProofs.OctonionsSedenions

/-!
# Pillar III — 27-Dimensional Exceptional Albert Jordan Algebra `J_3(O)`,
  Freudenthal Cubic Adjoint, Exact Cubic Cayley-Hamilton Theorem & Cayley Plane `OP^2` (`QM-020`)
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

/-- Unnormalized rank-1 element `P(u,v)` in `J_3(O(Z))` satisfying `P# = 0`, `det P = 0`, and
    `P o2 P = 2 * Tr(P) * P` (so `P / Tr(P)` is idempotent over `Q`; primitivity and the
    parametrization of `OP^2` are not formalized here). -/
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

/-- Explicit instance checking the Jordan power identity `(X² ∘ Y) ∘ X = X² ∘ (Y ∘ X)` on one concrete
    pair `(X, Y)` while witnessing strict non-associativity `(X ∘ Y) ∘ Z ≠ X ∘ (Y ∘ Z)`.
    (The universal Jordan identity for all `X, Y ∈ J_3(O)` is not formalized here.) -/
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

end

end Octonionica.AlbertJordan
