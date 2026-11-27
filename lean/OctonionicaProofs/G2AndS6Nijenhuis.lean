module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec

/-!
# Pillar II — 7D Octonionic Cross Product, `G2` Calibrated 3-Form & Derivations,
  and Exact Universal `S^6` Nijenhuis Non-Integrability Obstruction (`XGEOM-031`, `GR-057`)
-/

namespace Octonionica.G2AndS6Nijenhuis

open Octonionica.Spec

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
    (full identification `g_2 = Der(O)` and `dim g_2 = 14` are not formalized here). -/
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

/-- **Universal Constant-Norm Nijenhuis Non-Integrability Theorem on `S^6` (`XGEOM-031`):**
    For EVERY point `p ∈ Z^7` and EVERY tangent pair `X, Y ⊥ p`:
    `‖N_J(p; X, Y)‖² = 16 ‖p‖⁶ (‖X‖² ‖Y‖² - ⟨X, Y⟩²) - 16 ‖p‖⁴ ⟨J_p X, Y⟩²`.
    Hence at every point of `S^6` and for every complex-orthogonal nonzero tangent pair (`⟨X,Y⟩ = ⟨J_p X,Y⟩ = 0`),
    the canonical `G2`-invariant octonionic almost-complex structure is strictly non-integrable (`N_J ≠ 0`). -/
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

end

end Octonionica.G2AndS6Nijenhuis
