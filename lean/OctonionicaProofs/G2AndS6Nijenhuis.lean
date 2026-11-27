module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec
public import OctonionicaProofs.OctonionsSedenions

/-!
# Pillar II — 7D Octonionic Cross Product, Full 14D Lie Algebra `g_2 = Der(O(Z))`,
  and Cleared-Denominator Integer `S^6` Nijenhuis Norm Identity (`XGEOM-031`, `GR-057`)
-/

namespace Octonionica.G2AndS6Nijenhuis

open Octonionica.Spec
open Octonionica.OctonionsSedenions

@[expose] public section

theorem cross7_skew (u v : Vec7) : Vec7.cross u v = Vec7.neg (Vec7.cross v u) := by
  cases u; cases v
  simp [Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.neg, Oct.mul]
  grind

theorem cross7_ortho_left (u v : Vec7) : Vec7.dot (Vec7.cross u v) u = 0 := by
  cases u; cases v
  simp [Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.mul]
  grind

theorem cross7_ortho_right (u v : Vec7) : Vec7.dot (Vec7.cross u v) v = 0 := by
  cases u; cases v
  simp [Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.mul]
  grind

/-- Exact 7D Lagrange Norm Identity: `‖u ×_7 v‖² = ‖u‖² ‖v‖² - ⟨u, v⟩²`. -/
theorem cross7_lagrange_norm (u v : Vec7) :
    Vec7.normSq (Vec7.cross u v) = Vec7.normSq u * Vec7.normSq v - Vec7.dot u v * Vec7.dot u v := by
  cases u; cases v
  simp [Vec7.normSq, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.mul]
  grind

/-- Total skew-symmetry of the 3-form `phi(u, v, w) = ⟨u ×_7 v, w⟩` on `Z^7`
    (calibration is not formalized here). -/
theorem phi3_totally_skew (u v w : Vec7) :
    Vec7.phi3 u v w = -Vec7.phi3 v u w ∧ Vec7.phi3 u v w = Vec7.phi3 v w u := by
  cases u; cases v; cases w
  constructor <;> (simp [Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.mul]; grind)

/-- Exact Malcev-Jacobi Associator Defect Identity: `2 * J(u, v, w) = -3 * Im([u, v, w]_O)`. -/
theorem malcev_jacobi_associator_defect (u v w : Vec7) :
    Vec7.smul 2 (Vec7.jacobi u v w) =
      Vec7.smul (-3) (Vec7.ofOct (Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w))) := by
  cases u; cases v; cases w
  simp [Vec7.smul, Vec7.jacobi, Vec7.add, Vec7.cross, Vec7.ofOct, Vec7.toOct, Oct.assoc, Oct.sub, Oct.mul]
  grind

/-- Explicit witness that the 7D cross product violates the Lie Jacobi identity. -/
theorem cross7_violates_jacobi :
    Vec7.jacobi ⟨1,0,0,0,0,0,0⟩ ⟨0,1,0,0,0,0,0⟩ ⟨0,0,1,0,0,0,0⟩ ≠ Vec7.zero := by
  decide

/-- Two explicit derivations of `O(Z)` satisfying the Leibniz rule `D(xy) = D(x)y + xD(y)`
    (see `g2_deriv_iff_unique_basis14_comb` below for the full 14-dimensional rank characterization
    `Der(O(Z)) ≅ g_2(Z)` and `g2_deriv_preserves_phi3` for universal 3-form invariance). -/
theorem g2_derivA_leibniz (x y : Oct) :
    g2DerivA (Oct.mul x y) = Oct.add (Oct.mul (g2DerivA x) y) (Oct.mul x (g2DerivA y)) := by
  cases x; cases y
  simp [g2DerivA, Oct.mul, Oct.add]
  grind

theorem g2_derivB_leibniz (x y : Oct) :
    g2DerivB (Oct.mul x y) = Oct.add (Oct.mul (g2DerivB x) y) (Oct.mul x (g2DerivB y)) := by
  cases x; cases y
  simp [g2DerivB, Oct.mul, Oct.add]
  grind

/-- The two explicit derivations of `O(Z)` do not commute: `[D_A, D_B](e_3) ≠ 0`. -/
theorem g2_derivs_noncommuting :
    g2DerivA (g2DerivB (Oct.basis 3)) ≠ g2DerivB (g2DerivA (Oct.basis 3)) := by
  decide

/-- Integer model of `J_p(v) = p ×_7 v`: `J_p²(v) = -‖p‖² v` for `v ⊥ p`. -/
theorem s6_almost_complex_sq (p v : Vec7) (hperp : Vec7.dot p v = 0) :
    Vec7.cross p (Vec7.cross p v) = Vec7.smul (-Vec7.normSq p) v := by
  cases p; cases v
  simp [Vec7.dot] at hperp
  simp [Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.smul, Vec7.normSq, Vec7.dot, Oct.mul]
  grind

/-- Integer nearly Kähler identity `(∇_X J) X = 0` for the cleared-denominator expression `s6NablaJ`
    (the smooth manifold `S^6` and Levi-Civita connection are not formalized here). -/
theorem s6_strictly_nearly_kahler (p X : Vec7) :
    Vec7.s6NablaJ p X X = Vec7.zero := by
  cases p; cases X
  simp [Vec7.s6NablaJ, Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.sub, Vec7.smul, Vec7.dot, Vec7.normSq, Vec7.zero, Oct.mul]
  grind

/-- Degree-3 Gray-Nijenhuis algebraic identity for `X, Y ⊥ p`:
    `(p ×_7 X) ×_7 Y + ⟨X, Y⟩ p = - p ×_7 (X ×_7 Y)`. -/
private theorem cross7_gray_degree3 (p X Y : Vec7)
    (hX : Vec7.dot p X = 0) (hY : Vec7.dot p Y = 0) :
    Vec7.add (Vec7.cross (Vec7.cross p X) Y) (Vec7.smul (Vec7.dot X Y) p) =
      Vec7.neg (Vec7.cross p (Vec7.cross X Y)) := by
  cases p; cases X; cases Y
  simp [Vec7.dot] at hX hY
  simp [Vec7.add, Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.smul, Vec7.dot, Vec7.neg, Oct.mul]
  grind

private theorem s6_nablaJ_gray_intertwine (p X Y : Vec7)
    (hX : Vec7.dot p X = 0) (hY : Vec7.dot p Y = 0) :
    Vec7.s6NablaJ p (Vec7.cross p X) Y = Vec7.neg (Vec7.cross p (Vec7.s6NablaJ p X Y)) := by
  have hg := cross7_gray_degree3 p X Y hX hY
  have hdot_px : Vec7.dot (Vec7.cross (Vec7.cross p X) Y) p = -(Vec7.normSq p * Vec7.dot X Y) := by
    have hd := congrArg (Vec7.dot · p) hg
    have hperp : Vec7.dot (Vec7.neg (Vec7.cross p (Vec7.cross X Y))) p = 0 := by
      have h0 := cross7_ortho_left p (Vec7.cross X Y)
      generalize Vec7.cross p (Vec7.cross X Y) = w at h0 ⊢
      cases w; cases p; simp [Vec7.dot, Vec7.neg] at h0 ⊢; grind
    have hadd_d : ∀ (a b c : Vec7), Vec7.dot (Vec7.add a b) c = Vec7.dot a c + Vec7.dot b c := by
      intro a b c; cases a; cases b; cases c; simp [Vec7.dot, Vec7.add]; grind
    have hsm_d : ∀ (k : Int) (a c : Vec7), Vec7.dot (Vec7.smul k a) c = k * Vec7.dot a c := by
      intro k a c; cases a; cases c; simp [Vec7.dot, Vec7.smul]; grind
    rw [hadd_d, hsm_d, hperp] at hd
    unfold Vec7.normSq; grind
  have hcross_sub : ∀ (a b c : Vec7), Vec7.cross a (Vec7.sub b c) = Vec7.sub (Vec7.cross a b) (Vec7.cross a c) := by
    intro a b c; cases a; cases b; cases c; simp [Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.sub, Oct.mul]; grind
  have hcross_sc : ∀ (k : Int) (a b : Vec7), Vec7.cross a (Vec7.smul k b) = Vec7.smul k (Vec7.cross a b) := by
    intro k a b; cases a; cases b; simp [Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.smul, Oct.mul]; grind
  have hcross_self : ∀ (a : Vec7), Vec7.cross a a = Vec7.zero := by
    intro a; cases a; simp [Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.zero, Oct.mul]; grind
  simp only [Vec7.s6NablaJ]
  rw [hdot_px, hcross_sub, hcross_sc, hcross_sc, hcross_self]
  generalize Vec7.cross (Vec7.cross p X) Y = C at hg ⊢
  generalize Vec7.cross p (Vec7.cross X Y) = D at hg ⊢
  cases p; cases C; cases D
  simp [Vec7.add, Vec7.sub, Vec7.smul, Vec7.neg, Vec7.zero, Vec7.normSq, Vec7.dot] at hg ⊢
  grind

private theorem s6_nablaJ_skew (p X Y : Vec7) :
    Vec7.s6NablaJ p Y X = Vec7.neg (Vec7.s6NablaJ p X Y) := by
  simp only [Vec7.s6NablaJ]
  rw [cross7_skew Y X]
  generalize Vec7.cross X Y = C
  cases p; cases C
  simp [Vec7.sub, Vec7.smul, Vec7.neg, Vec7.dot]
  grind

/-- Exact reduction of the full covariant Nijenhuis tensor on `S^6`:
    `N_J(p; X, Y) = -4 * J_p((∇_X J) Y)` for all `X, Y ⊥ p`. -/
theorem s6_nijenhuis_exact_formula (p X Y : Vec7)
    (hX : Vec7.dot p X = 0) (hY : Vec7.dot p Y = 0) :
    Vec7.s6Nijenhuis p X Y = Vec7.smul (-4) (Vec7.cross p (Vec7.s6NablaJ p X Y)) := by
  simp only [Vec7.s6Nijenhuis]
  rw [s6_nablaJ_gray_intertwine p X Y hX hY,
      s6_nablaJ_gray_intertwine p Y X hY hX,
      s6_nablaJ_skew p X Y]
  have hcross_neg : ∀ (a b : Vec7), Vec7.cross a (Vec7.neg b) = Vec7.neg (Vec7.cross a b) := by
    intro a b; cases a; cases b; simp [Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.neg, Oct.mul]; grind
  have hcross_sub : ∀ (a b c : Vec7), Vec7.cross a (Vec7.sub b c) = Vec7.sub (Vec7.cross a b) (Vec7.cross a c) := by
    intro a b c; cases a; cases b; cases c; simp [Vec7.cross, Vec7.toOct, Vec7.ofOct, Vec7.sub, Oct.mul]; grind
  rw [hcross_neg, hcross_sub, hcross_neg]
  generalize Vec7.cross p (Vec7.s6NablaJ p X Y) = W
  cases W
  simp [Vec7.add, Vec7.sub, Vec7.neg, Vec7.smul]
  grind

/-- Helper: `⟨p, (∇_X J) Y⟩ = 0` identically (covariant derivative stays tangent to `S^6`). -/
theorem s6_nablaJ_tangent (p X Y : Vec7) :
    Vec7.dot p (Vec7.s6NablaJ p X Y) = 0 := by
  cases p; cases X; cases Y
  simp [Vec7.s6NablaJ, Vec7.dot, Vec7.sub, Vec7.smul, Vec7.normSq, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.mul]
  grind

/-- Exact squared norm of `(∇_X J) Y`: `‖(∇_X J) Y‖² = ‖p‖⁴ (‖X‖² ‖Y‖² - ⟨X,Y⟩²) - ‖p‖² ⟨J_p X, Y⟩²`. -/
theorem s6_nablaJ_normSq (p X Y : Vec7) :
    Vec7.normSq (Vec7.s6NablaJ p X Y) =
      Vec7.normSq p * Vec7.normSq p * (Vec7.normSq X * Vec7.normSq Y - Vec7.dot X Y * Vec7.dot X Y) -
      Vec7.normSq p * (Vec7.dot (Vec7.cross p X) Y * Vec7.dot (Vec7.cross p X) Y) := by
  have hL := cross7_lagrange_norm X Y
  have hphi : Vec7.dot (Vec7.cross X Y) p = Vec7.dot (Vec7.cross p X) Y := by
    have h2 := (phi3_totally_skew p X Y).2
    simpa [Vec7.phi3] using h2.symm
  -- Direct norm expansion of `P2 * c - <c, p> * p`
  have hexp : ∀ (c : Vec7),
      Vec7.normSq (Vec7.sub (Vec7.smul (Vec7.normSq p) c) (Vec7.smul (Vec7.dot c p) p)) =
      Vec7.normSq p * Vec7.normSq p * Vec7.normSq c - Vec7.normSq p * (Vec7.dot c p * Vec7.dot c p) := by
    intro c
    cases p; cases c
    simp [Vec7.normSq, Vec7.dot, Vec7.sub, Vec7.smul]
    grind
  unfold Vec7.s6NablaJ
  rw [hexp (Vec7.cross X Y), hL, hphi]

/-- **Cleared-Denominator Integer `S^6` Nijenhuis Norm Identity (`XGEOM-031`):**
    For every `p ∈ Z^7` and all `X, Y ∈ Z^7` with `⟨p, X⟩ = ⟨p, Y⟩ = 0`:
    `‖N_J(p; X, Y)‖² = 16 ‖p‖⁶ (‖X‖² ‖Y‖² - ⟨X, Y⟩²) - 16 ‖p‖⁴ ⟨J_p X, Y⟩²`.
    (Smooth `S^6` manifold identification and transfer to `R^7` lie outside Lean.) -/
theorem s6_nijenhuis_universal_norm_obstruction (p X Y : Vec7)
    (hX : Vec7.dot p X = 0) (hY : Vec7.dot p Y = 0) :
    Vec7.normSq (Vec7.s6Nijenhuis p X Y) =
      16 * (Vec7.normSq p * Vec7.normSq p * Vec7.normSq p) *
        (Vec7.normSq X * Vec7.normSq Y - Vec7.dot X Y * Vec7.dot X Y) -
      16 * (Vec7.normSq p * Vec7.normSq p) *
        (Vec7.dot (Vec7.cross p X) Y * Vec7.dot (Vec7.cross p X) Y) := by
  rw [s6_nijenhuis_exact_formula p X Y hX hY]
  have hsc : ∀ (k : Int) (v : Vec7), Vec7.normSq (Vec7.smul k v) = k * k * Vec7.normSq v := by
    intro k v; cases v; simp [Vec7.normSq, Vec7.dot, Vec7.smul]; grind
  rw [hsc (-4), cross7_lagrange_norm p (Vec7.s6NablaJ p X Y), s6_nablaJ_tangent p X Y, s6_nablaJ_normSq p X Y]
  grind

theorem s6_nijenhuis_nowhere_zero_on_complex_ortho (p X Y : Vec7)
    (hp : 0 < Vec7.normSq p) (hXn : 0 < Vec7.normSq X) (hYn : 0 < Vec7.normSq Y)
    (hX : Vec7.dot p X = 0) (hY : Vec7.dot p Y = 0)
    (hXY : Vec7.dot X Y = 0) (hJXY : Vec7.dot (Vec7.cross p X) Y = 0) :
    0 < Vec7.normSq (Vec7.s6Nijenhuis p X Y) ∧ Vec7.s6Nijenhuis p X Y ≠ Vec7.zero := by
  have hN := s6_nijenhuis_universal_norm_obstruction p X Y hX hY
  rw [hXY, hJXY] at hN
  have hP2 : 0 < Vec7.normSq p * Vec7.normSq p := Int.mul_pos hp hp
  have hP3 : 0 < Vec7.normSq p * Vec7.normSq p * Vec7.normSq p := Int.mul_pos hP2 hp
  have hXYn : 0 < Vec7.normSq X * Vec7.normSq Y := Int.mul_pos hXn hYn
  have hprod : 0 < (Vec7.normSq p * Vec7.normSq p * Vec7.normSq p) * (Vec7.normSq X * Vec7.normSq Y) :=
    Int.mul_pos hP3 hXYn
  have h16 : 16 * (Vec7.normSq p * Vec7.normSq p * Vec7.normSq p) * (Vec7.normSq X * Vec7.normSq Y - 0 * 0) -
             16 * (Vec7.normSq p * Vec7.normSq p) * (0 * 0) =
             16 * ((Vec7.normSq p * Vec7.normSq p * Vec7.normSq p) * (Vec7.normSq X * Vec7.normSq Y)) := by
    grind
  rw [h16] at hN
  have hpos : 0 < Vec7.normSq (Vec7.s6Nijenhuis p X Y) := by omega
  refine ⟨hpos, ?_⟩
  intro hz
  rw [hz] at hpos
  simp [Vec7.normSq, Vec7.dot, Vec7.zero] at hpos

-- ============================================================================
-- FULL 14-DIMENSIONAL EXCEPTIONAL LIE ALGEBRA g_2(Z) = Der(O(Z))
-- ============================================================================

/-- Extract the 14 free skew-symmetric coordinates of a linear map `L : O(Z) → O(Z)`. -/
def g2Coords (L : LinOct) (k : Fin 14) : Int :=
  match k.val with
  | 0  => L.c2.e3
  | 1  => L.c2.e5
  | 2  => L.c2.e6
  | 3  => L.c2.e7
  | 4  => L.c3.e4
  | 5  => L.c3.e5
  | 6  => L.c3.e6
  | 7  => L.c3.e7
  | 8  => L.c4.e5
  | 9  => L.c4.e6
  | 10 => L.c4.e7
  | 11 => L.c5.e6
  | 12 => L.c5.e7
  | _  => L.c6.e7

private theorem linOct_apply_add (A B : LinOct) (x : Oct) :
    (LinOct.add A B).apply x = Oct.add (A.apply x) (B.apply x) := by
  cases A with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases B with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  cases a0; cases a1; cases a2; cases a3; cases a4; cases a5; cases a6; cases a7
  cases b0; cases b1; cases b2; cases b3; cases b4; cases b5; cases b6; cases b7
  cases x
  simp only [LinOct.add, LinOct.apply, Oct.add, Oct.smul]
  congr 1 <;> grind

private theorem linOct_apply_sub (A B : LinOct) (x : Oct) :
    (LinOct.sub A B).apply x = Oct.sub (A.apply x) (B.apply x) := by
  cases A with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases B with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  cases a0; cases a1; cases a2; cases a3; cases a4; cases a5; cases a6; cases a7
  cases b0; cases b1; cases b2; cases b3; cases b4; cases b5; cases b6; cases b7
  cases x
  simp only [LinOct.sub, LinOct.apply, Oct.sub, Oct.add, Oct.smul]
  congr 1 <;> grind

private theorem linOct_apply_smul (k : Int) (A : LinOct) (x : Oct) :
    (LinOct.smul k A).apply x = Oct.smul k (A.apply x) := by
  cases A with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases a0; cases a1; cases a2; cases a3; cases a4; cases a5; cases a6; cases a7
  cases x
  simp only [LinOct.smul, LinOct.apply, Oct.add, Oct.smul]
  congr 1 <;> grind

private theorem linOct_apply_oct_add (A : LinOct) (x y : Oct) :
    A.apply (Oct.add x y) = Oct.add (A.apply x) (A.apply y) := by
  cases A with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases a0; cases a1; cases a2; cases a3; cases a4; cases a5; cases a6; cases a7
  cases x; cases y
  simp only [LinOct.apply, Oct.add, Oct.smul]
  congr 1 <;> grind

private theorem linOct_apply_comp (A B : LinOct) (x : Oct) :
    (LinOct.comp A B).apply x = A.apply (B.apply x) := by
  have hadd := linOct_apply_oct_add A
  have hsmul : ∀ (k : Int) (v : Oct), A.apply (Oct.smul k v) = Oct.smul k (A.apply v) := by
    intro k v
    cases A with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    cases a0; cases a1; cases a2; cases a3; cases a4; cases a5; cases a6; cases a7
    cases v
    simp only [LinOct.apply, Oct.add, Oct.smul]
    congr 1 <;> grind
  change (LinOct.comp A B).apply x =
    A.apply (Oct.add (Oct.add (Oct.add (Oct.smul x.e0 B.c0) (Oct.smul x.e1 B.c1))
                              (Oct.add (Oct.smul x.e2 B.c2) (Oct.smul x.e3 B.c3)))
                     (Oct.add (Oct.add (Oct.smul x.e4 B.c4) (Oct.smul x.e5 B.c5))
                              (Oct.add (Oct.smul x.e6 B.c6) (Oct.smul x.e7 B.c7))))
  simp only [hadd, hsmul]
  rfl

private theorem isOctDeriv_add {A B : LinOct} (hA : IsOctDeriv A) (hB : IsOctDeriv B) :
    IsOctDeriv (LinOct.add A B) := by
  intro x y
  rw [linOct_apply_add, linOct_apply_add, linOct_apply_add, hA x y, hB x y]
  have hml : ∀ (p q r : Oct), Oct.mul (Oct.add p q) r = Oct.add (Oct.mul p r) (Oct.mul q r) := by
    intro p q r; cases p; cases q; cases r; simp [Oct.mul, Oct.add]; grind
  have hmr : ∀ (p q r : Oct), Oct.mul p (Oct.add q r) = Oct.add (Oct.mul p q) (Oct.mul p r) := by
    intro p q r; cases p; cases q; cases r; simp [Oct.mul, Oct.add]; grind
  rw [hml, hmr]
  generalize Oct.mul (A.apply x) y = t1
  generalize Oct.mul (B.apply x) y = t2
  generalize Oct.mul x (A.apply y) = t3
  generalize Oct.mul x (B.apply y) = t4
  cases t1; cases t2; cases t3; cases t4; simp [Oct.add]; grind

private theorem isOctDeriv_smul (k : Int) {A : LinOct} (hA : IsOctDeriv A) :
    IsOctDeriv (LinOct.smul k A) := by
  intro x y
  rw [linOct_apply_smul, linOct_apply_smul, linOct_apply_smul, hA x y]
  have hml : ∀ (p q : Oct), Oct.mul (Oct.smul k p) q = Oct.smul k (Oct.mul p q) := by
    intro p q; cases p; cases q; simp [Oct.mul, Oct.smul]; grind
  have hmr : ∀ (p q : Oct), Oct.mul p (Oct.smul k q) = Oct.smul k (Oct.mul p q) := by
    intro p q; cases p; cases q; simp [Oct.mul, Oct.smul]; grind
  have ha : ∀ (p q : Oct), Oct.smul k (Oct.add p q) = Oct.add (Oct.smul k p) (Oct.smul k q) := by
    intro p q; cases p; cases q; simp [Oct.add, Oct.smul]; grind
  rw [hml, hmr, ha]

/-- **All 14 unimodular basis generators of `g_2(Z)` satisfy the universal octonion Leibniz rule.** -/
theorem g2_basis14_leibniz (k : Fin 14) : IsOctDeriv (g2Basis k) := by
  intro x y
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _  => cases x; cases y; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 1, _  => cases x; cases y; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 2, _  => cases x; cases y; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 3, _  => cases x; cases y; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 4, _  => cases x; cases y; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 5, _  => cases x; cases y; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 6, _  => cases x; cases y; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 7, _  => cases x; cases y; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 8, _  => cases x; cases y; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 9, _  => cases x; cases y; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 10, _ => cases x; cases y; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 11, _ => cases x; cases y; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 12, _ => cases x; cases y; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 13, _ => cases x; cases y; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind

private theorem g2Basis_0  : g2Basis ⟨0,  by decide⟩ = ⟨Oct.zero, ⟨0,0,0,0,0,0,1,0⟩, ⟨0,0,0,1,0,0,0,0⟩, ⟨0,0,-1,0,0,0,0,0⟩, Oct.zero, Oct.zero, ⟨0,-1,0,0,0,0,0,0⟩, Oct.zero⟩ := by decide
private theorem g2Basis_1  : g2Basis ⟨1,  by decide⟩ = ⟨Oct.zero, ⟨0,0,0,0,0,0,0,-1⟩, ⟨0,0,0,0,0,1,0,0⟩, Oct.zero, Oct.zero, ⟨0,0,-1,0,0,0,0,0⟩, Oct.zero, ⟨0,1,0,0,0,0,0,0⟩⟩ := by decide
private theorem g2Basis_2  : g2Basis ⟨2,  by decide⟩ = ⟨Oct.zero, ⟨0,0,0,-1,0,0,0,0⟩, ⟨0,0,0,0,0,0,1,0⟩, ⟨0,1,0,0,0,0,0,0⟩, Oct.zero, Oct.zero, ⟨0,0,-1,0,0,0,0,0⟩, Oct.zero⟩ := by decide
private theorem g2Basis_3  : g2Basis ⟨3,  by decide⟩ = ⟨Oct.zero, ⟨0,0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,0,0,1⟩, Oct.zero, Oct.zero, ⟨0,-1,0,0,0,0,0,0⟩, Oct.zero, ⟨0,0,-1,0,0,0,0,0⟩⟩ := by decide
private theorem g2Basis_4  : g2Basis ⟨4,  by decide⟩ = ⟨Oct.zero, ⟨0,0,0,0,0,-1,0,0⟩, Oct.zero, ⟨0,0,0,0,1,0,0,0⟩, ⟨0,0,0,-1,0,0,0,0⟩, ⟨0,1,0,0,0,0,0,0⟩, Oct.zero, Oct.zero⟩ := by decide
private theorem g2Basis_5  : g2Basis ⟨5,  by decide⟩ = ⟨Oct.zero, ⟨0,0,0,0,1,0,0,0⟩, Oct.zero, ⟨0,0,0,0,0,1,0,0⟩, ⟨0,-1,0,0,0,0,0,0⟩, ⟨0,0,0,-1,0,0,0,0⟩, Oct.zero, Oct.zero⟩ := by decide
private theorem g2Basis_6  : g2Basis ⟨6,  by decide⟩ = ⟨Oct.zero, ⟨0,0,1,0,0,0,0,0⟩, ⟨0,-1,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,1,0⟩, Oct.zero, Oct.zero, ⟨0,0,0,-1,0,0,0,0⟩, Oct.zero⟩ := by decide
private theorem g2Basis_7  : g2Basis ⟨7,  by decide⟩ = ⟨Oct.zero, Oct.zero, ⟨0,0,0,0,-1,0,0,0⟩, ⟨0,0,0,0,0,0,0,1⟩, ⟨0,0,1,0,0,0,0,0⟩, Oct.zero, Oct.zero, ⟨0,0,0,-1,0,0,0,0⟩⟩ := by decide
private theorem g2Basis_8  : g2Basis ⟨8,  by decide⟩ = ⟨Oct.zero, ⟨0,0,0,-1,0,0,0,0⟩, Oct.zero, ⟨0,1,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,1,0,0⟩, ⟨0,0,0,0,-1,0,0,0⟩, Oct.zero, Oct.zero⟩ := by decide
private theorem g2Basis_9  : g2Basis ⟨9,  by decide⟩ = ⟨Oct.zero, ⟨0,0,0,0,0,0,0,1⟩, Oct.zero, Oct.zero, ⟨0,0,0,0,0,0,1,0⟩, Oct.zero, ⟨0,0,0,0,-1,0,0,0⟩, ⟨0,-1,0,0,0,0,0,0⟩⟩ := by decide
private theorem g2Basis_10 : g2Basis ⟨10, by decide⟩ = ⟨Oct.zero, ⟨0,0,0,0,0,0,-1,0⟩, Oct.zero, Oct.zero, ⟨0,0,0,0,0,0,0,1⟩, Oct.zero, ⟨0,1,0,0,0,0,0,0⟩, ⟨0,0,0,0,-1,0,0,0⟩⟩ := by decide
private theorem g2Basis_11 : g2Basis ⟨11, by decide⟩ = ⟨Oct.zero, Oct.zero, ⟨0,0,0,0,-1,0,0,0⟩, Oct.zero, ⟨0,0,1,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,1,0⟩, ⟨0,0,0,0,0,-1,0,0⟩, Oct.zero⟩ := by decide
private theorem g2Basis_12 : g2Basis ⟨12, by decide⟩ = ⟨Oct.zero, ⟨0,0,-1,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0,0⟩, Oct.zero, Oct.zero, ⟨0,0,0,0,0,0,0,1⟩, Oct.zero, ⟨0,0,0,0,0,-1,0,0⟩⟩ := by decide
private theorem g2Basis_13 : g2Basis ⟨13, by decide⟩ = ⟨Oct.zero, ⟨0,0,0,0,1,0,0,0⟩, Oct.zero, Oct.zero, ⟨0,-1,0,0,0,0,0,0⟩, Oct.zero, ⟨0,0,0,0,0,0,0,1⟩, ⟨0,0,0,0,0,0,-1,0⟩⟩ := by decide

private theorem g2LinComb_eq_explicit (c : Fin 14 → Int) :
    let a0  := c ⟨0,  by decide⟩; let a1  := c ⟨1,  by decide⟩
    let a2  := c ⟨2,  by decide⟩; let a3  := c ⟨3,  by decide⟩
    let a4  := c ⟨4,  by decide⟩; let a5  := c ⟨5,  by decide⟩
    let a6  := c ⟨6,  by decide⟩; let a7  := c ⟨7,  by decide⟩
    let a8  := c ⟨8,  by decide⟩; let a9  := c ⟨9,  by decide⟩
    let a10 := c ⟨10, by decide⟩; let a11 := c ⟨11, by decide⟩
    let a12 := c ⟨12, by decide⟩; let a13 := c ⟨13, by decide⟩
    g2LinComb c =
      ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
       ⟨0, 0, a6 - a12, -a2 - a8, a5 + a13, a3 - a4, a0 - a10, -a1 + a9⟩,
       ⟨0, -a6 + a12, 0, a0, -a7 - a11, a1, a2, a3⟩,
       ⟨0, a2 + a8, -a0, 0, a4, a5, a6, a7⟩,
       ⟨0, -a5 - a13, a7 + a11, -a4, 0, a8, a9, a10⟩,
       ⟨0, -a3 + a4, -a1, -a5, -a8, 0, a11, a12⟩,
       ⟨0, -a0 + a10, -a2, -a6, -a9, -a11, 0, a13⟩,
       ⟨0, a1 - a9, -a3, -a7, -a10, -a12, -a13, 0⟩⟩ := by
  dsimp only
  unfold g2LinComb
  rw [g2Basis_0, g2Basis_1, g2Basis_2, g2Basis_3, g2Basis_4, g2Basis_5, g2Basis_6,
      g2Basis_7, g2Basis_8, g2Basis_9, g2Basis_10, g2Basis_11, g2Basis_12, g2Basis_13]
  simp only [LinOct.add, LinOct.smul, Oct.add, Oct.smul, Oct.zero, LinOct.mk.injEq, Oct.mk.injEq]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

/-- Coordinate recovery: reading the 14 free entries of `g2LinComb c` recovers `c` identically. -/
theorem g2_coords_linComb (c : Fin 14 → Int) (k : Fin 14) :
    g2Coords (g2LinComb c) k = c k := by
  rw [g2LinComb_eq_explicit c]
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _  => rfl
  | 1, _  => rfl
  | 2, _  => rfl
  | 3, _  => rfl
  | 4, _  => rfl
  | 5, _  => rfl
  | 6, _  => rfl
  | 7, _  => rfl
  | 8, _  => rfl
  | 9, _  => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl

/-- **Exact Linear Independence of the 14 `g_2` Basis Generators:**
    `∑ c_k D_k = 0 → ∀ k, c_k = 0`. -/
theorem g2_basis14_linear_independent (c : Fin 14 → Int) (h : g2LinComb c = LinOct.zero) :
    ∀ k : Fin 14, c k = 0 := by
  intro k
  have hk := congrArg (fun L => g2Coords L k) h
  rw [g2_coords_linComb c k] at hk
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
  | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ =>
    simpa [g2Coords, LinOct.zero, Oct.zero] using hk

private theorem g2_deriv_cols_0_3 (L : LinOct) (hL : IsOctDeriv L) :
    L.c0 = (g2LinComb (g2Coords L)).c0 ∧
    L.c1 = (g2LinComb (g2Coords L)).c1 ∧
    L.c2 = (g2LinComb (g2Coords L)).c2 ∧
    L.c3 = (g2LinComb (g2Coords L)).c3 := by
  rw [g2LinComb_eq_explicit (g2Coords L)]
  have h00 := hL (Oct.basis 0) (Oct.basis 0)
  have h11 := hL (Oct.basis 1) (Oct.basis 1)
  have h22 := hL (Oct.basis 2) (Oct.basis 2)
  have h33 := hL (Oct.basis 3) (Oct.basis 3)
  have h44 := hL (Oct.basis 4) (Oct.basis 4)
  have h55 := hL (Oct.basis 5) (Oct.basis 5)
  have h66 := hL (Oct.basis 6) (Oct.basis 6)
  have h77 := hL (Oct.basis 7) (Oct.basis 7)
  have s12 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 2))
  have s13 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 3))
  have s14 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 4))
  have s15 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 5))
  have s16 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 6))
  have s17 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 7))
  have s23 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 3))
  have s24 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 4))
  have s25 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 5))
  have s26 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 6))
  have s27 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 7))
  have s34 := congrArg Oct.e0 (hL (Oct.basis 3) (Oct.basis 4))
  have s35 := congrArg Oct.e0 (hL (Oct.basis 3) (Oct.basis 5))
  have s36 := congrArg Oct.e0 (hL (Oct.basis 3) (Oct.basis 6))
  have s37 := congrArg Oct.e0 (hL (Oct.basis 3) (Oct.basis 7))
  have s45 := congrArg Oct.e0 (hL (Oct.basis 4) (Oct.basis 5))
  have s46 := congrArg Oct.e0 (hL (Oct.basis 4) (Oct.basis 6))
  have s47 := congrArg Oct.e0 (hL (Oct.basis 4) (Oct.basis 7))
  have s56 := congrArg Oct.e0 (hL (Oct.basis 5) (Oct.basis 6))
  have s57 := congrArg Oct.e0 (hL (Oct.basis 5) (Oct.basis 7))
  have s67 := congrArg Oct.e0 (hL (Oct.basis 6) (Oct.basis 7))
  have f15 := congrArg Oct.e3 (hL (Oct.basis 1) (Oct.basis 2))
  have f13 := congrArg Oct.e5 (hL (Oct.basis 1) (Oct.basis 2))
  have f17 := congrArg Oct.e6 (hL (Oct.basis 1) (Oct.basis 2))
  have f16 := congrArg Oct.e7 (hL (Oct.basis 1) (Oct.basis 2))
  have f12 := congrArg Oct.e2 (hL (Oct.basis 5) (Oct.basis 6))
  have f14 := congrArg Oct.e4 (hL (Oct.basis 5) (Oct.basis 6))
  have f24 := congrArg Oct.e6 (hL (Oct.basis 2) (Oct.basis 3))
  clear hL
  cases L with | mk c0 c1 c2 c3 c4 c5 c6 c7 =>
  cases c0; cases c1; cases c2; cases c3; cases c4; cases c5; cases c6; cases c7
  simp only [LinOct.apply, Oct.basis, Oct.mul, Oct.add, Oct.smul,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero, Oct.mk.injEq] at h00 h11 h22 h33 h44 h55 h66 h77
  simp only [LinOct.apply, Oct.basis, Oct.mul, Oct.add, Oct.smul,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero] at s12 s13 s14 s15 s16 s17 s23 s24 s25 s26 s27
  simp only [LinOct.apply, Oct.basis, Oct.mul, Oct.add, Oct.smul,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero] at s34 s35 s36 s37 s45 s46 s47 s56 s57 s67
  simp only [LinOct.apply, Oct.basis, Oct.mul, Oct.add, Oct.smul,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero] at f15 f13 f17 f16 f12 f14 f24
  rcases h00 with ⟨z00, z01, z02, z03, z04, z05, z06, z07⟩
  rcases h11 with ⟨d11, d10, _, _, _, _, _, _⟩
  rcases h22 with ⟨d22, _, d20, _, _, _, _, _⟩
  rcases h33 with ⟨d33, _, _, d30, _, _, _, _⟩
  rcases h44 with ⟨d44, _, _, _, d40, _, _, _⟩
  rcases h55 with ⟨d55, _, _, _, _, d50, _, _⟩
  rcases h66 with ⟨d66, _, _, _, _, _, d60, _⟩
  rcases h77 with ⟨d77, _, _, _, _, _, _, d70⟩
  simp only [g2Coords, Oct.mk.injEq]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, trivial,  by omega, trivial,  trivial,  trivial⟩,
          ⟨by omega, by omega, by omega, by omega, trivial,  trivial,  trivial,  trivial⟩⟩

private theorem g2_deriv_cols_4_7 (L : LinOct) (hL : IsOctDeriv L) :
    L.c4 = (g2LinComb (g2Coords L)).c4 ∧
    L.c5 = (g2LinComb (g2Coords L)).c5 ∧
    L.c6 = (g2LinComb (g2Coords L)).c6 ∧
    L.c7 = (g2LinComb (g2Coords L)).c7 := by
  rw [g2LinComb_eq_explicit (g2Coords L)]
  have h00 := hL (Oct.basis 0) (Oct.basis 0)
  have h11 := hL (Oct.basis 1) (Oct.basis 1)
  have h22 := hL (Oct.basis 2) (Oct.basis 2)
  have h33 := hL (Oct.basis 3) (Oct.basis 3)
  have h44 := hL (Oct.basis 4) (Oct.basis 4)
  have h55 := hL (Oct.basis 5) (Oct.basis 5)
  have h66 := hL (Oct.basis 6) (Oct.basis 6)
  have h77 := hL (Oct.basis 7) (Oct.basis 7)
  have s12 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 2))
  have s13 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 3))
  have s14 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 4))
  have s15 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 5))
  have s16 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 6))
  have s17 := congrArg Oct.e0 (hL (Oct.basis 1) (Oct.basis 7))
  have s23 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 3))
  have s24 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 4))
  have s25 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 5))
  have s26 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 6))
  have s27 := congrArg Oct.e0 (hL (Oct.basis 2) (Oct.basis 7))
  have s34 := congrArg Oct.e0 (hL (Oct.basis 3) (Oct.basis 4))
  have s35 := congrArg Oct.e0 (hL (Oct.basis 3) (Oct.basis 5))
  have s36 := congrArg Oct.e0 (hL (Oct.basis 3) (Oct.basis 6))
  have s37 := congrArg Oct.e0 (hL (Oct.basis 3) (Oct.basis 7))
  have s45 := congrArg Oct.e0 (hL (Oct.basis 4) (Oct.basis 5))
  have s46 := congrArg Oct.e0 (hL (Oct.basis 4) (Oct.basis 6))
  have s47 := congrArg Oct.e0 (hL (Oct.basis 4) (Oct.basis 7))
  have s56 := congrArg Oct.e0 (hL (Oct.basis 5) (Oct.basis 6))
  have s57 := congrArg Oct.e0 (hL (Oct.basis 5) (Oct.basis 7))
  have s67 := congrArg Oct.e0 (hL (Oct.basis 6) (Oct.basis 7))
  have f15 := congrArg Oct.e3 (hL (Oct.basis 1) (Oct.basis 2))
  have f13 := congrArg Oct.e5 (hL (Oct.basis 1) (Oct.basis 2))
  have f17 := congrArg Oct.e6 (hL (Oct.basis 1) (Oct.basis 2))
  have f16 := congrArg Oct.e7 (hL (Oct.basis 1) (Oct.basis 2))
  have f12 := congrArg Oct.e2 (hL (Oct.basis 5) (Oct.basis 6))
  have f14 := congrArg Oct.e4 (hL (Oct.basis 5) (Oct.basis 6))
  have f24 := congrArg Oct.e6 (hL (Oct.basis 2) (Oct.basis 3))
  clear hL
  cases L with | mk c0 c1 c2 c3 c4 c5 c6 c7 =>
  cases c0; cases c1; cases c2; cases c3; cases c4; cases c5; cases c6; cases c7
  simp only [LinOct.apply, Oct.basis, Oct.mul, Oct.add, Oct.smul,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero, Oct.mk.injEq] at h00 h11 h22 h33 h44 h55 h66 h77
  simp only [LinOct.apply, Oct.basis, Oct.mul, Oct.add, Oct.smul,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero] at s12 s13 s14 s15 s16 s17 s23 s24 s25 s26 s27
  simp only [LinOct.apply, Oct.basis, Oct.mul, Oct.add, Oct.smul,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero] at s34 s35 s36 s37 s45 s46 s47 s56 s57 s67
  simp only [LinOct.apply, Oct.basis, Oct.mul, Oct.add, Oct.smul,
             Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero] at f15 f13 f17 f16 f12 f14 f24
  rcases h00 with ⟨z00, z01, z02, z03, z04, z05, z06, z07⟩
  rcases h11 with ⟨d11, d10, _, _, _, _, _, _⟩
  rcases h22 with ⟨d22, _, d20, _, _, _, _, _⟩
  rcases h33 with ⟨d33, _, _, d30, _, _, _, _⟩
  rcases h44 with ⟨d44, _, _, _, d40, _, _, _⟩
  rcases h55 with ⟨d55, _, _, _, _, d50, _, _⟩
  rcases h66 with ⟨d66, _, _, _, _, _, d60, _⟩
  rcases h77 with ⟨d77, _, _, _, _, _, _, d70⟩
  simp only [g2Coords, Oct.mk.injEq]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, trivial,  trivial,  trivial⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, trivial,  trivial⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

/-- **Full Rank-14 Characterization of `g_2(Z) = Der(O(Z))`:**
    A `Z`-linear endomorphism `L : O(Z) → O(Z)` is an octonion derivation IF AND ONLY IF
    there exists a UNIQUE 14-tuple `c : Fin 14 → Int` such that `L = g2LinComb c`! -/
theorem g2_deriv_iff_unique_basis14_comb (L : LinOct) :
    IsOctDeriv L ↔ (∃ c : Fin 14 → Int, L = g2LinComb c ∧ ∀ c', L = g2LinComb c' → c' = c) := by
  constructor
  · intro hL
    refine ⟨g2Coords L, ?_, ?_⟩
    · have h1 := g2_deriv_cols_0_3 L hL
      have h2 := g2_deriv_cols_4_7 L hL
      generalize g2LinComb (g2Coords L) = R at h1 h2 ⊢
      cases L; cases R
      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · intro c' hc'
      funext k
      have hk := congrArg (fun M => g2Coords M k) hc'
      rw [g2_coords_linComb c' k] at hk
      exact hk.symm
  · rintro ⟨c, rfl, _⟩
    unfold g2LinComb
    exact isOctDeriv_add
      (isOctDeriv_add
        (isOctDeriv_add (isOctDeriv_add (isOctDeriv_smul _ (g2_basis14_leibniz _))
                                        (isOctDeriv_smul _ (g2_basis14_leibniz _)))
                        (isOctDeriv_add (isOctDeriv_smul _ (g2_basis14_leibniz _))
                                        (isOctDeriv_smul _ (g2_basis14_leibniz _))))
        (isOctDeriv_add (isOctDeriv_add (isOctDeriv_smul _ (g2_basis14_leibniz _))
                                        (isOctDeriv_smul _ (g2_basis14_leibniz _)))
                        (isOctDeriv_smul _ (g2_basis14_leibniz _))))
      (isOctDeriv_add
        (isOctDeriv_add (isOctDeriv_add (isOctDeriv_smul _ (g2_basis14_leibniz _))
                                        (isOctDeriv_smul _ (g2_basis14_leibniz _)))
                        (isOctDeriv_add (isOctDeriv_smul _ (g2_basis14_leibniz _))
                                        (isOctDeriv_smul _ (g2_basis14_leibniz _))))
        (isOctDeriv_add (isOctDeriv_add (isOctDeriv_smul _ (g2_basis14_leibniz _))
                                        (isOctDeriv_smul _ (g2_basis14_leibniz _)))
                        (isOctDeriv_smul _ (g2_basis14_leibniz _))))

/-- **Lie Algebra Closure of `g_2(Z) = Der(O(Z))`:**
    The commutator `[A, B] = A ∘ B - B ∘ A` of any two octonion derivations is again a derivation. -/
theorem g2_deriv_bracket_closed (A B : LinOct) (hA : IsOctDeriv A) (hB : IsOctDeriv B) :
    IsOctDeriv (LinOct.bracket A B) := by
  intro x y
  unfold LinOct.bracket
  rw [linOct_apply_sub, linOct_apply_sub, linOct_apply_sub,
      linOct_apply_comp, linOct_apply_comp, linOct_apply_comp,
      linOct_apply_comp, linOct_apply_comp, linOct_apply_comp]
  rw [hB x y, linOct_apply_oct_add A, hA (B.apply x) y, hA x (B.apply y)]
  rw [hA x y, linOct_apply_oct_add B, hB (A.apply x) y, hB x (A.apply y)]
  have hml : ∀ (p q r : Oct), Oct.mul (Oct.sub p q) r = Oct.sub (Oct.mul p r) (Oct.mul q r) := by
    intro p q r; cases p; cases q; cases r; simp [Oct.mul, Oct.sub]; grind
  have hmr : ∀ (p q r : Oct), Oct.mul p (Oct.sub q r) = Oct.sub (Oct.mul p q) (Oct.mul p r) := by
    intro p q r; cases p; cases q; cases r; simp [Oct.mul, Oct.sub]; grind
  rw [hml, hmr]
  generalize Oct.mul (A.apply (B.apply x)) y = t1
  generalize Oct.mul (B.apply x) (A.apply y) = t2
  generalize Oct.mul (A.apply x) (B.apply y) = t3
  generalize Oct.mul x (A.apply (B.apply y)) = t4
  generalize Oct.mul (B.apply (A.apply x)) y = t5
  generalize Oct.mul x (B.apply (A.apply y)) = t6
  cases t1; cases t2; cases t3; cases t4; cases t5; cases t6
  simp [Oct.add, Oct.sub]; grind

private theorem g2_basis14_preserves_phi3 (k : Fin 14) (u v w : Vec7) :
    Vec7.phi3 ((g2Basis k).apply7 u) v w +
    Vec7.phi3 u ((g2Basis k).apply7 v) w +
    Vec7.phi3 u v ((g2Basis k).apply7 w) = 0 := by
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 1, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 2, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 3, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 4, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 5, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 6, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 7, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 8, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 9, _  => cases u; cases v; cases w; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 10, _ => cases u; cases v; cases w; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 11, _ => cases u; cases v; cases w; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 12, _ => cases u; cases v; cases w; simp [g2Basis, LinOct.sub, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.sub, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind
  | 13, _ => cases u; cases v; cases w; simp [g2Basis, LinOct.add, LinOct.skewPair, LinOct.apply7, LinOct.apply, Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.basis, Oct.add, Oct.neg, Oct.smul, Oct.zero, Oct.mul]; grind

/-- **Universal `g_2`-Invariance of the 3-Form `φ`:**
    Every octonion derivation `L ∈ Der(O(Z))` infinitesimally preserves the 3-form `φ(u, v, w) = ⟨u ×_7 v, w⟩`:
    `φ(L u, v, w) + φ(u, L v, w) + φ(u, v, L w) = 0` for all `u, v, w ∈ Z^7`. -/
theorem g2_deriv_preserves_phi3 (L : LinOct) (hL : IsOctDeriv L) (u v w : Vec7) :
    Vec7.phi3 (L.apply7 u) v w + Vec7.phi3 u (L.apply7 v) w + Vec7.phi3 u v (L.apply7 w) = 0 := by
  have hphi_add : ∀ (A B : LinOct),
      (Vec7.phi3 (A.apply7 u) v w + Vec7.phi3 u (A.apply7 v) w + Vec7.phi3 u v (A.apply7 w) = 0) →
      (Vec7.phi3 (B.apply7 u) v w + Vec7.phi3 u (B.apply7 v) w + Vec7.phi3 u v (B.apply7 w) = 0) →
      (Vec7.phi3 ((LinOct.add A B).apply7 u) v w +
       Vec7.phi3 u ((LinOct.add A B).apply7 v) w +
       Vec7.phi3 u v ((LinOct.add A B).apply7 w) = 0) := by
    intro A B hA hB
    have h1 : ∀ t, (LinOct.add A B).apply7 t = Vec7.add (A.apply7 t) (B.apply7 t) := by
      intro t; simp only [LinOct.apply7, linOct_apply_add]; generalize A.apply (Vec7.toOct t) = p; generalize B.apply (Vec7.toOct t) = q; cases p; cases q; rfl
    have hp1 : ∀ a b, Vec7.phi3 (Vec7.add a b) v w = Vec7.phi3 a v w + Vec7.phi3 b v w := by
      intro a b; cases a; cases b; cases v; cases w; simp [Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.add, Vec7.toOct, Vec7.ofOct, Oct.mul]; grind
    have hp2 : ∀ a b, Vec7.phi3 u (Vec7.add a b) w = Vec7.phi3 u a w + Vec7.phi3 u b w := by
      intro a b; cases a; cases b; cases u; cases w; simp [Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.add, Vec7.toOct, Vec7.ofOct, Oct.mul]; grind
    have hp3 : ∀ a b, Vec7.phi3 u v (Vec7.add a b) = Vec7.phi3 u v a + Vec7.phi3 u v b := by
      intro a b; cases a; cases b; cases u; cases v; simp [Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.add, Vec7.toOct, Vec7.ofOct, Oct.mul]; grind
    rw [h1 u, h1 v, h1 w, hp1, hp2, hp3]; omega
  have hphi_smul : ∀ (c : Int) (A : LinOct),
      (Vec7.phi3 (A.apply7 u) v w + Vec7.phi3 u (A.apply7 v) w + Vec7.phi3 u v (A.apply7 w) = 0) →
      (Vec7.phi3 ((LinOct.smul c A).apply7 u) v w +
       Vec7.phi3 u ((LinOct.smul c A).apply7 v) w +
       Vec7.phi3 u v ((LinOct.smul c A).apply7 w) = 0) := by
    intro c A hA
    have h1 : ∀ t, (LinOct.smul c A).apply7 t = Vec7.smul c (A.apply7 t) := by
      intro t; simp only [LinOct.apply7, linOct_apply_smul]; generalize A.apply (Vec7.toOct t) = p; cases p; rfl
    have hp1 : ∀ a, Vec7.phi3 (Vec7.smul c a) v w = c * Vec7.phi3 a v w := by
      intro a; cases a; cases v; cases w; simp [Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.smul, Vec7.toOct, Vec7.ofOct, Oct.mul]; grind
    have hp2 : ∀ a, Vec7.phi3 u (Vec7.smul c a) w = c * Vec7.phi3 u a w := by
      intro a; cases a; cases u; cases w; simp [Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.smul, Vec7.toOct, Vec7.ofOct, Oct.mul]; grind
    have hp3 : ∀ a, Vec7.phi3 u v (Vec7.smul c a) = c * Vec7.phi3 u v a := by
      intro a; cases a; cases u; cases v; simp [Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.smul, Vec7.toOct, Vec7.ofOct, Oct.mul]; grind
    rw [h1 u, h1 v, h1 w, hp1, hp2, hp3]; grind
  rcases (g2_deriv_iff_unique_basis14_comb L).mp hL with ⟨c, rfl, _⟩
  unfold g2LinComb
  exact hphi_add _ _
    (hphi_add _ _
      (hphi_add _ _ (hphi_add _ _ (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))
                                  (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w)))
                    (hphi_add _ _ (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))
                                  (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))))
      (hphi_add _ _ (hphi_add _ _ (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))
                                  (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w)))
                    (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))))
    (hphi_add _ _
      (hphi_add _ _ (hphi_add _ _ (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))
                                  (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w)))
                    (hphi_add _ _ (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))
                                  (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))))
      (hphi_add _ _ (hphi_add _ _ (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))
                                  (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w)))
                    (hphi_smul _ _ (g2_basis14_preserves_phi3 _ u v w))))

-- ============================================================================
-- HARVEY-LAWSON EXACT ALGEBRAIC G2 CALIBRATION IDENTITY & g2 SEMISIMPLICITY (v1.3.0)
-- ============================================================================

private theorem oct_im_sum_assoc_formula (u v w : Vec7) :
    Vec7.add
      (Vec7.ofOct (Oct.mul (Oct.mul (Vec7.toOct u) (Vec7.toOct v)) (Vec7.toOct w)))
      (Vec7.ofOct (Oct.mul (Vec7.toOct u) (Oct.mul (Vec7.toOct v) (Vec7.toOct w)))) =
    Vec7.smul 2 (Vec7.sub (Vec7.sub (Vec7.smul (Vec7.dot u w) v) (Vec7.smul (Vec7.dot v w) u))
                          (Vec7.smul (Vec7.dot u v) w)) := by
  cases u; cases v; cases w
  simp only [Vec7.add, Vec7.sub, Vec7.smul, Vec7.dot, Vec7.ofOct, Vec7.toOct, Oct.mul, Vec7.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem oct_triple_real_eq_neg_phi3 (u v w : Vec7) :
    (Oct.mul (Oct.mul (Vec7.toOct u) (Vec7.toOct v)) (Vec7.toOct w)).e0 = -Vec7.phi3 u v w ∧
    (Oct.mul (Vec7.toOct u) (Oct.mul (Vec7.toOct v) (Vec7.toOct w))).e0 = -Vec7.phi3 u v w := by
  cases u; cases v; cases w
  simp only [Vec7.phi3, Vec7.dot, Vec7.cross, Vec7.toOct, Vec7.ofOct, Oct.mul]
  exact ⟨by grind, by grind⟩

private theorem vec7_parallelogram (a b : Vec7) :
    Vec7.normSq (Vec7.sub a b) + Vec7.normSq (Vec7.add a b) =
      2 * Vec7.normSq a + 2 * Vec7.normSq b := by
  cases a; cases b
  simp only [Vec7.normSq, Vec7.dot, Vec7.sub, Vec7.add]
  grind

private theorem vec7_lincomb3_normSq (α β γ : Int) (u v w : Vec7) :
    Vec7.normSq (Vec7.smul 2 (Vec7.sub (Vec7.sub (Vec7.smul α v) (Vec7.smul β u)) (Vec7.smul γ w))) =
      4 * (α * α * Vec7.normSq v + β * β * Vec7.normSq u + γ * γ * Vec7.normSq w
           - 2 * α * β * Vec7.dot u v - 2 * α * γ * Vec7.dot v w + 2 * β * γ * Vec7.dot u w) := by
  cases u; cases v; cases w
  simp only [Vec7.normSq, Vec7.dot, Vec7.sub, Vec7.smul]
  grind

private theorem oct_normSq_split (x : Oct) :
    Oct.normSq x = x.e0 * x.e0 + Vec7.normSq (Vec7.ofOct x) := by
  cases x
  simp only [Oct.normSq, Vec7.normSq, Vec7.dot, Vec7.ofOct]
  grind

private theorem vec7_normSq_toOct (u : Vec7) :
    Oct.normSq (Vec7.toOct u) = Vec7.normSq u := by
  cases u
  simp only [Oct.normSq, Vec7.normSq, Vec7.dot, Vec7.toOct]
  grind

private theorem vec7_normSq_nonneg_and_zero_iff (a : Vec7) :
    0 ≤ Vec7.normSq a ∧ (Vec7.normSq a = 0 ↔ a = Vec7.zero) := by
  cases a with | mk a1 a2 a3 a4 a5 a6 a7 =>
  have h1 := int_sq_nonneg a1; have h2 := int_sq_nonneg a2; have h3 := int_sq_nonneg a3
  have h4 := int_sq_nonneg a4; have h5 := int_sq_nonneg a5; have h6 := int_sq_nonneg a6
  have h7 := int_sq_nonneg a7
  have hsq0 : ∀ t : Int, t * t = 0 → t = 0 := fun t ht => by
    by_cases h0 : t = 0
    · exact h0
    · exfalso
      by_cases hp : 0 < t
      · have := Int.mul_le_mul hp hp (by omega) (by omega); omega
      · have hn : 1 ≤ -t := by omega
        have := Int.mul_le_mul hn hn (by omega) (by omega)
        have heq : (-t) * (-t) = t * t := by grind
        omega
  simp only [Vec7.normSq, Vec7.dot, Vec7.zero, Vec7.mk.injEq]
  refine ⟨by omega, ⟨fun h => ?_, fun h => by rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide⟩⟩
  exact ⟨hsq0 a1 (by omega), hsq0 a2 (by omega), hsq0 a3 (by omega), hsq0 a4 (by omega),
         hsq0 a5 (by omega), hsq0 a6 (by omega), hsq0 a7 (by omega)⟩

/-- **Harvey–Lawson Exact Algebraic `G_2` Calibration Identity (Theorem IV.1.6 over `Z^7`, `v1.3.0`):**
    For ALL `u, v, w ∈ Z^7`,
      `4 * det G(u, v, w) = 4 * phi(u, v, w)^2 + ‖Im([u, v, w]_O)‖^2`,
    proved without degree-6 coordinate expansion via `oct_degen_graves_eight_square` and the
    parallelogram law on `Im((uv)w)` and `Im(u(vw))`! -/
theorem phi3_harvey_lawson_calibration_identity (u v w : Vec7) :
    4 * Vec7.gramDet3 u v w =
      4 * (Vec7.phi3 u v w * Vec7.phi3 u v w) +
      Vec7.normSq (Vec7.ofOct (Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w))) := by
  let pOct := Oct.mul (Oct.mul (Vec7.toOct u) (Vec7.toOct v)) (Vec7.toOct w)
  let qOct := Oct.mul (Vec7.toOct u) (Oct.mul (Vec7.toOct v) (Vec7.toOct w))
  have hp_norm : Oct.normSq pOct = Vec7.normSq u * Vec7.normSq v * Vec7.normSq w := by
    dsimp only [pOct]
    rw [oct_degen_graves_eight_square, oct_degen_graves_eight_square,
        vec7_normSq_toOct, vec7_normSq_toOct, vec7_normSq_toOct]
  have hq_norm : Oct.normSq qOct = Vec7.normSq u * Vec7.normSq v * Vec7.normSq w := by
    dsimp only [qOct]
    rw [oct_degen_graves_eight_square, oct_degen_graves_eight_square,
        vec7_normSq_toOct, vec7_normSq_toOct, vec7_normSq_toOct]
    exact (Int.mul_assoc _ _ _).symm
  have hre := oct_triple_real_eq_neg_phi3 u v w
  have hp_im : Vec7.normSq (Vec7.ofOct pOct) =
      Vec7.normSq u * Vec7.normSq v * Vec7.normSq w - Vec7.phi3 u v w * Vec7.phi3 u v w := by
    have hs := oct_normSq_split pOct
    rw [hp_norm, hre.1] at hs
    grind
  have hq_im : Vec7.normSq (Vec7.ofOct qOct) =
      Vec7.normSq u * Vec7.normSq v * Vec7.normSq w - Vec7.phi3 u v w * Vec7.phi3 u v w := by
    have hs := oct_normSq_split qOct
    rw [hq_norm, hre.2] at hs
    grind
  have hpar := vec7_parallelogram (Vec7.ofOct pOct) (Vec7.ofOct qOct)
  have hsum := oct_im_sum_assoc_formula u v w
  have hdw : Vec7.dot u w = Vec7.dot w u := by cases u; cases w; simp [Vec7.dot]; grind
  have hsum_norm : Vec7.normSq (Vec7.add (Vec7.ofOct pOct) (Vec7.ofOct qOct)) =
      4 * (Vec7.dot w u * Vec7.dot w u * Vec7.normSq v +
           Vec7.dot v w * Vec7.dot v w * Vec7.normSq u +
           Vec7.dot u v * Vec7.dot u v * Vec7.normSq w -
           2 * Vec7.dot u v * Vec7.dot v w * Vec7.dot w u) := by
    change Vec7.normSq (Vec7.add (Vec7.ofOct (Oct.mul (Oct.mul (Vec7.toOct u) (Vec7.toOct v)) (Vec7.toOct w)))
                                 (Vec7.ofOct (Oct.mul (Vec7.toOct u) (Oct.mul (Vec7.toOct v) (Vec7.toOct w))))) = _
    rw [hsum, vec7_lincomb3_normSq, hdw]; grind
  have hassoc_sub : Vec7.ofOct (Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w)) =
      Vec7.sub (Vec7.ofOct pOct) (Vec7.ofOct qOct) := by
    unfold Oct.assoc; dsimp only [pOct, qOct]
    generalize Oct.mul (Oct.mul (Vec7.toOct u) (Vec7.toOct v)) (Vec7.toOct w) = a
    generalize Oct.mul (Vec7.toOct u) (Oct.mul (Vec7.toOct v) (Vec7.toOct w)) = b
    cases a; cases b; rfl
  rw [hassoc_sub]
  unfold Vec7.gramDet3
  rw [hp_im, hq_im, hsum_norm] at hpar
  clear hp_norm hq_norm hre hp_im hq_im hsum hdw hsum_norm hassoc_sub
  grind

/-- **Algebraic Comass-1 Calibration Bound for `φ` (`v1.3.0`):**
    For ALL `u, v, w ∈ Z^7`, `phi(u, v, w)^2 ≤ det G(u, v, w)`, with equality IF AND ONLY IF
    `[u, v, w]_O = 0` (associative 3-plane condition), achieved with equality `1 = 1` on `(e1, e2, e4)`!
    (Differential `dφ = 0` on smooth 7-manifolds remains outside Lean scope.) -/
theorem phi3_comass_one_calibration (u v w : Vec7) :
    Vec7.phi3 u v w * Vec7.phi3 u v w ≤ Vec7.gramDet3 u v w ∧
    (Vec7.phi3 u v w * Vec7.phi3 u v w = Vec7.gramDet3 u v w ↔
      Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w) = Oct.zero) := by
  have hid := phi3_harvey_lawson_calibration_identity u v w
  have hnn := vec7_normSq_nonneg_and_zero_iff (Vec7.ofOct (Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w)))
  have hre := oct_triple_real_eq_neg_phi3 u v w
  have hassoc_re : (Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w)).e0 = 0 := by
    unfold Oct.assoc Oct.sub
    simp only [hre.1, hre.2]; omega
  refine ⟨by omega, ⟨fun heq => ?_, fun h0 => ?_⟩⟩
  · have him0 : Vec7.ofOct (Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w)) = Vec7.zero :=
      hnn.2.mp (by omega)
    generalize Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w) = a at hassoc_re him0 ⊢
    cases a
    simp only [Vec7.ofOct, Vec7.zero, Vec7.mk.injEq] at him0
    rcases him0 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [Oct.zero, Oct.mk.injEq]
    exact ⟨hassoc_re, h1, h2, h3, h4, h5, h6, h7⟩
  · rw [h0] at hid
    have hz : Vec7.normSq (Vec7.ofOct Oct.zero) = 0 := by decide
    rw [hz] at hid; omega

private theorem linOct_ext (A B : LinOct) (h : ∀ x : Oct, A.apply x = B.apply x) : A = B := by
  have h0 := h (Oct.basis 0); have h1 := h (Oct.basis 1); have h2 := h (Oct.basis 2); have h3 := h (Oct.basis 3)
  have h4 := h (Oct.basis 4); have h5 := h (Oct.basis 5); have h6 := h (Oct.basis 6); have h7 := h (Oct.basis 7)
  cases A with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases B with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  cases a0; cases a1; cases a2; cases a3; cases a4; cases a5; cases a6; cases a7
  cases b0; cases b1; cases b2; cases b3; cases b4; cases b5; cases b6; cases b7
  simp only [LinOct.apply, Oct.basis, Oct.smul, Oct.add,
             Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- **Universal Lie Algebra Jacobi Identity on `End_Z(O(Z))` (hence on `g_2(Z)`):**
    `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0` for all `A, B, C : LinOct`. -/
theorem g2_deriv_bracket_jacobi (A B C : LinOct) :
    LinOct.add (LinOct.add (LinOct.bracket A (LinOct.bracket B C))
                           (LinOct.bracket B (LinOct.bracket C A)))
               (LinOct.bracket C (LinOct.bracket A B)) = LinOct.zero := by
  apply linOct_ext; intro x
  have hsub : ∀ (M : LinOct) (p q : Oct), M.apply (Oct.sub p q) = Oct.sub (M.apply p) (M.apply q) := by
    intro M p q; cases M with | mk m0 m1 m2 m3 m4 m5 m6 m7 =>
    cases m0; cases m1; cases m2; cases m3; cases m4; cases m5; cases m6; cases m7; cases p; cases q
    simp only [LinOct.apply, Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  have h0 : LinOct.zero.apply x = Oct.zero := by
    cases x; simp [LinOct.zero, LinOct.apply, Oct.zero, Oct.smul, Oct.add]
  rw [h0, linOct_apply_add, linOct_apply_add]
  simp only [LinOct.bracket, linOct_apply_sub, linOct_apply_comp, hsub]
  generalize A.apply (B.apply (C.apply x)) = abc
  generalize A.apply (C.apply (B.apply x)) = acb
  generalize B.apply (A.apply (C.apply x)) = bac
  generalize B.apply (C.apply (A.apply x)) = bca
  generalize C.apply (A.apply (B.apply x)) = cab
  generalize C.apply (B.apply (A.apply x)) = cba
  cases abc; cases acb; cases bac; cases bca; cases cab; cases cba
  simp [Oct.add, Oct.sub, Oct.zero]; grind

/-- **Rank-2 Cartan Subalgebra Witness inside `g_2(Z)`:**
    `g2Basis 0` and `g2Basis 10` are distinct nonzero derivations whose Lie bracket vanishes identically. -/
theorem g2_cartan_rank2_commuting :
    LinOct.bracket (g2Basis ⟨0, by decide⟩) (g2Basis ⟨10, by decide⟩) = LinOct.zero ∧
    g2Basis ⟨0, by decide⟩ ≠ LinOct.zero ∧
    g2Basis ⟨10, by decide⟩ ≠ LinOct.zero ∧
    g2Basis ⟨0, by decide⟩ ≠ g2Basis ⟨10, by decide⟩ := by
  decide

private theorem g2_trace_sq_formula (c : Fin 14 → Int) :
    LinOct.trace (LinOct.comp (g2LinComb c) (g2LinComb c)) =
      -4 * (c ⟨0, by decide⟩ * c ⟨0, by decide⟩ + c ⟨10, by decide⟩ * c ⟨10, by decide⟩ - c ⟨0, by decide⟩ * c ⟨10, by decide⟩)
      -4 * (c ⟨1, by decide⟩ * c ⟨1, by decide⟩ + c ⟨9, by decide⟩ * c ⟨9, by decide⟩ - c ⟨1, by decide⟩ * c ⟨9, by decide⟩)
      -4 * (c ⟨2, by decide⟩ * c ⟨2, by decide⟩ + c ⟨8, by decide⟩ * c ⟨8, by decide⟩ + c ⟨2, by decide⟩ * c ⟨8, by decide⟩)
      -4 * (c ⟨3, by decide⟩ * c ⟨3, by decide⟩ + c ⟨4, by decide⟩ * c ⟨4, by decide⟩ - c ⟨3, by decide⟩ * c ⟨4, by decide⟩)
      -4 * (c ⟨5, by decide⟩ * c ⟨5, by decide⟩ + c ⟨13, by decide⟩ * c ⟨13, by decide⟩ + c ⟨5, by decide⟩ * c ⟨13, by decide⟩)
      -4 * (c ⟨6, by decide⟩ * c ⟨6, by decide⟩ + c ⟨12, by decide⟩ * c ⟨12, by decide⟩ - c ⟨6, by decide⟩ * c ⟨12, by decide⟩)
      -4 * (c ⟨7, by decide⟩ * c ⟨7, by decide⟩ + c ⟨11, by decide⟩ * c ⟨11, by decide⟩ + c ⟨7, by decide⟩ * c ⟨11, by decide⟩) := by
  rw [g2LinComb_eq_explicit c]
  simp only [LinOct.trace, LinOct.comp, LinOct.apply, Oct.add, Oct.smul]
  grind

/-- **Strict Negative-Definiteness of the Invariant Trace Form on `g_2(Z)` (Semisimplicity / Compactness):**
    For EVERY octonion derivation `L ∈ g_2(Z) = Der(O(Z))`, `Tr(L ∘ L) ≤ 0`, with `Tr(L ∘ L) = 0 ↔ L = 0`,
    decomposing explicitly across the 7 orthogonal rank-2 `A_2` Cartan planes! -/
theorem g2_trace_form_negative_definite (L : LinOct) (hL : IsOctDeriv L) :
    LinOct.trace (LinOct.comp L L) ≤ 0 ∧
    (LinOct.trace (LinOct.comp L L) = 0 ↔ L = LinOct.zero) := by
  have ha2_nn : ∀ a b : Int, 0 ≤ a * a + b * b - a * b ∧ (a * a + b * b - a * b = 0 → a = 0 ∧ b = 0) := by
    intro a b
    have h1 := int_sq_nonneg a; have h2 := int_sq_nonneg b; have h3 := int_sq_nonneg (a - b)
    have hid : 2 * (a * a + b * b - a * b) = (a - b) * (a - b) + a * a + b * b := by grind
    have hsq0 : ∀ t : Int, t * t = 0 → t = 0 := fun t ht => by
      by_cases h0 : t = 0
      · exact h0
      · exfalso
        by_cases hp : 0 < t
        · have := Int.mul_le_mul hp hp (by omega) (by omega); omega
        · have hn : 1 ≤ -t := by omega
          have := Int.mul_le_mul hn hn (by omega) (by omega)
          have heq : (-t) * (-t) = t * t := by grind
          omega
    exact ⟨by omega, fun hz => ⟨hsq0 a (by omega), hsq0 b (by omega)⟩⟩
  have ha2_p : ∀ a b : Int, 0 ≤ a * a + b * b + a * b ∧ (a * a + b * b + a * b = 0 → a = 0 ∧ b = 0) := by
    intro a b
    have h := ha2_nn a (-b)
    have heq : a * a + (-b) * (-b) - a * (-b) = a * a + b * b + a * b := by grind
    rw [heq] at h
    exact ⟨h.1, fun hz => by have ⟨ha, hb⟩ := h.2 hz; omega⟩
  rcases (g2_deriv_iff_unique_basis14_comb L).mp hL with ⟨c, rfl, _⟩
  rw [g2_trace_sq_formula c]
  have b0 := ha2_nn (c ⟨0, by decide⟩) (c ⟨10, by decide⟩)
  have b1 := ha2_nn (c ⟨1, by decide⟩) (c ⟨9, by decide⟩)
  have b2 := ha2_p  (c ⟨2, by decide⟩) (c ⟨8, by decide⟩)
  have b3 := ha2_nn (c ⟨3, by decide⟩) (c ⟨4, by decide⟩)
  have b5 := ha2_p  (c ⟨5, by decide⟩) (c ⟨13, by decide⟩)
  have b6 := ha2_nn (c ⟨6, by decide⟩) (c ⟨12, by decide⟩)
  have b7 := ha2_p  (c ⟨7, by decide⟩) (c ⟨11, by decide⟩)
  refine ⟨by omega, ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · have ⟨z0, z10⟩ := b0.2 (by omega)
    have ⟨z1, z9⟩ := b1.2 (by omega)
    have ⟨z2, z8⟩ := b2.2 (by omega)
    have ⟨z3, z4⟩ := b3.2 (by omega)
    have ⟨z5, z13⟩ := b5.2 (by omega)
    have ⟨z6, z12⟩ := b6.2 (by omega)
    have ⟨z7, z11⟩ := b7.2 (by omega)
    simp only [g2LinComb, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13]
    decide
  · have hc0 : ∀ k : Fin 14, c k = 0 := fun k => by
      have hk := congrArg (fun M => g2Coords M k) h0
      rw [g2_coords_linComb c k] at hk
      rw [hk]; rcases k with ⟨kv, hkv⟩
      match kv, hkv with
      | 0, _  => change g2Coords LinOct.zero ⟨0, by decide⟩ = 0; decide
      | 1, _  => change g2Coords LinOct.zero ⟨1, by decide⟩ = 0; decide
      | 2, _  => change g2Coords LinOct.zero ⟨2, by decide⟩ = 0; decide
      | 3, _  => change g2Coords LinOct.zero ⟨3, by decide⟩ = 0; decide
      | 4, _  => change g2Coords LinOct.zero ⟨4, by decide⟩ = 0; decide
      | 5, _  => change g2Coords LinOct.zero ⟨5, by decide⟩ = 0; decide
      | 6, _  => change g2Coords LinOct.zero ⟨6, by decide⟩ = 0; decide
      | 7, _  => change g2Coords LinOct.zero ⟨7, by decide⟩ = 0; decide
      | 8, _  => change g2Coords LinOct.zero ⟨8, by decide⟩ = 0; decide
      | 9, _  => change g2Coords LinOct.zero ⟨9, by decide⟩ = 0; decide
      | 10, _ => change g2Coords LinOct.zero ⟨10, by decide⟩ = 0; decide
      | 11, _ => change g2Coords LinOct.zero ⟨11, by decide⟩ = 0; decide
      | 12, _ => change g2Coords LinOct.zero ⟨12, by decide⟩ = 0; decide
      | 13, _ => change g2Coords LinOct.zero ⟨13, by decide⟩ = 0; decide
    simp only [hc0]; decide

end

end Octonionica.G2AndS6Nijenhuis
