module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec

/-!
# OCTONIONICA Verification Interface (`Challenge.lean`)

Exports the exact pure-type theorem specifications (`t1`–`t7` and master conjunction)
with ZERO proof terms, for independent verification by `Solution.lean`.
-/

namespace Octonionica.Challenge

open Octonionica.Spec

@[expose] public section

def T1_OctonionsAndSedenions : Prop :=
  (∀ x y : Oct, Oct.normSq (Oct.mul x y) = Oct.normSq x * Oct.normSq y) ∧
  (∀ x y z : Oct, Oct.mul z (Oct.mul x (Oct.mul z y)) = Oct.mul (Oct.mul (Oct.mul z x) z) y) ∧
  (∀ x y z : Oct, Oct.mul (Oct.mul (Oct.mul x z) y) z = Oct.mul x (Oct.mul z (Oct.mul y z))) ∧
  (∀ x y z : Oct, Oct.mul (Oct.mul z x) (Oct.mul y z) = Oct.mul z (Oct.mul (Oct.mul x y) z)) ∧
  (Oct.assoc (Oct.basis 1) (Oct.basis 2) (Oct.basis 3) ≠ Oct.zero) ∧
  (∃ u v : Sed, u ≠ Sed.zero ∧ v ≠ Sed.zero ∧ Sed.mul u v = Sed.zero ∧
    Sed.normSq (Sed.mul u v) ≠ Sed.normSq u * Sed.normSq v)

def T2_G2AndS6Nijenhuis : Prop :=
  (∀ u v : Vec7, Vec7.normSq (Vec7.cross u v) = Vec7.normSq u * Vec7.normSq v - Vec7.dot u v * Vec7.dot u v) ∧
  (∀ u v w : Vec7, Vec7.smul 2 (Vec7.jacobi u v w) =
    Vec7.smul (-3) (Vec7.ofOct (Oct.assoc (Vec7.toOct u) (Vec7.toOct v) (Vec7.toOct w)))) ∧
  (∀ x y : Oct, g2DerivA (Oct.mul x y) = Oct.add (Oct.mul (g2DerivA x) y) (Oct.mul x (g2DerivA y))) ∧
  (∀ x y : Oct, g2DerivB (Oct.mul x y) = Oct.add (Oct.mul (g2DerivB x) y) (Oct.mul x (g2DerivB y))) ∧
  (g2DerivA (g2DerivB (Oct.basis 3)) ≠ g2DerivB (g2DerivA (Oct.basis 3))) ∧
  (∀ p X : Vec7, Vec7.s6NablaJ p X X = Vec7.zero) ∧
  (∀ p X Y : Vec7, Vec7.dot p X = 0 → Vec7.dot p Y = 0 →
    Vec7.normSq (Vec7.s6Nijenhuis p X Y) =
      16 * (Vec7.normSq p * Vec7.normSq p * Vec7.normSq p) *
        (Vec7.normSq X * Vec7.normSq Y - Vec7.dot X Y * Vec7.dot X Y) -
      16 * (Vec7.normSq p * Vec7.normSq p) *
        (Vec7.dot (Vec7.cross p X) Y * Vec7.dot (Vec7.cross p X) Y)) ∧
  (∀ p X Y : Vec7,
    Vec7.dot p X = 0 → Vec7.dot p Y = 0 →
    Vec7.dot X Y = 0 → Vec7.dot (Vec7.cross p X) Y = 0 →
    0 < Vec7.normSq p → 0 < Vec7.normSq X → 0 < Vec7.normSq Y →
    0 < Vec7.normSq (Vec7.s6Nijenhuis p X Y) ∧ Vec7.s6Nijenhuis p X Y ≠ Vec7.zero) ∧
  (∀ L : LinOct, IsOctDeriv L ↔ (∃ c : Fin 14 → Int, L = g2LinComb c ∧ ∀ c', L = g2LinComb c' → c' = c)) ∧
  (∀ A B : LinOct, IsOctDeriv A → IsOctDeriv B → IsOctDeriv (LinOct.bracket A B)) ∧
  (∀ L : LinOct, IsOctDeriv L → ∀ u v w : Vec7,
    Vec7.phi3 (L.apply7 u) v w + Vec7.phi3 u (L.apply7 v) w + Vec7.phi3 u v (L.apply7 w) = 0)

def T3_AlbertJordan27D : Prop :=
  (∀ X Y : Albert, Albert.mul2 X Y = Albert.mul2 Y X) ∧
  (∀ X : Albert, Albert.mul2 X (Albert.adjoint X) = Albert.smul (2 * Albert.det X) Albert.id) ∧
  (∀ X : Albert,
    let X2 := Albert.mul2 X X
    let X3 := Albert.mul2 X X2
    Albert.add (Albert.add X3 (Albert.smul (-2 * Albert.trace X) X2))
               (Albert.add (Albert.smul (4 * Albert.quadFormS X) X)
                           (Albert.smul (-4 * Albert.det X) Albert.id)) = Albert.zero) ∧
  (∀ u v : Oct,
    let P : Albert := ⟨1, Oct.normSq u, Oct.normSq v, Oct.mul (Oct.conj u) v, Oct.conj v, u⟩
    Albert.adjoint P = Albert.zero ∧ Albert.det P = 0 ∧
    Albert.mul2 P P = Albert.smul (2 * Albert.trace P) P) ∧
  (∀ X Y : Albert,
    Albert.mul2 (Albert.mul2 (Albert.mul2 X X) Y) X =
      Albert.mul2 (Albert.mul2 X X) (Albert.mul2 Y X)) ∧
  (∀ u v : Oct, ∀ X : Albert,
    let P : Albert := ⟨1, Oct.normSq u, Oct.normSq v, Oct.mul (Oct.conj u) v, Oct.conj v, u⟩
    Albert.sub (Albert.smul 2 (Albert.mul2 P (Albert.mul2 P X))) (Albert.mul2 (Albert.mul2 P P) X) =
      Albert.smul (2 * Albert.trace (Albert.mul2 P X)) P)

def T4_E8GolayLeechRamanujan : Prop :=
  (∀ x : Oct, IsInTwoE8 x → Oct.normSq x % 8 = 0) ∧
  (twoE8Basis.length = 8 ∧
   (∀ v ∈ twoE8Basis, IsInTwoE8 v ∧ Oct.normSq v = 8) ∧
   twoE8BasisGram = e8CartanScaled4 ∧
   matDetInt 8 e8Cartan = 1) ∧
  (∀ x : Oct,
    IsInTwoE8 x ↔
      ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Int,
        x = twoE8Comb c0 c1 c2 c3 c4 c5 c6 c7 ∧
        ∀ d0 d1 d2 d3 d4 d5 d6 d7 : Int,
          x = twoE8Comb d0 d1 d2 d3 d4 d5 d6 d7 →
          d0 = c0 ∧ d1 = c1 ∧ d2 = c2 ∧ d3 = c3 ∧ d4 = c4 ∧ d5 = c5 ∧ d6 = c6 ∧ d7 = c7) ∧
  (twoE8MinimalShell.length = 240 ∧
   twoE8MinimalShell.Nodup ∧
   (∀ x : Oct, x ∈ twoE8MinimalShell ↔ (IsInTwoE8 x ∧ Oct.normSq x = 8))) ∧
  (golayWeightSpectrum = (1, 759, 2576, 759, 1, 0)) ∧
  (let (_, w8, _, _, _, _) := golayWeightSpectrum
   128 * w8 + 24 * 4096 + 4 * (24 * 23 / 2) = 196560 ∧ 196560 + 324 = 196884) ∧
  (let d := delta1728Series 21
   let t := ramanujanTauSeries 21
   (d.all fun c => c % 1728 == 0) = true ∧
   ((List.range 20).all fun i =>
     let n := i + 1
     let tn := t.getD n 0
     tn != 0 && (tn - sigmaPow 11 n) % 691 == 0) = true) ∧
  (ramanujanTauSeries 21 = ramanujanEulerSeries 21) ∧
  (∀ x y : Vec24, IsInLeech24 x → IsInLeech24 y → IsInLeech24 (vec24Add x y)) ∧
  (∀ x : Vec24, IsInLeech24 x → IsInLeech24 (vec24Neg x)) ∧
  (∀ x : Vec24, IsInLeech24 x → vec24NormSq x % 16 = 0) ∧
  (∀ x : Vec24, IsInLeech24 x → (∃ j : Fin 24, x j ≠ 0) → 32 ≤ vec24NormSq x) ∧
  (∀ x : Vec24, IsInLeech24 x → vec24NormSq x = 32 →
    LeechShape42 x ∨ LeechShape28 x ∨ LeechShape31 x)

def T5_FibonacciAnyonsUniversal : Prop :=
  (mat2MulCyc fibF fibF = mat2IdCyc) ∧
  (mat3MulCyc (fibPentM2 fibF) (fibPentM1 fibF) =
    mat3MulCyc (fibPentR3 fibF) (mat3MulCyc (fibPentM1 fibF) (fibPentM2 fibF))) ∧
  (mat2MulCyc (mat2MulCyc fibR fibF) fibR =
    mat2ScCyc (Cyc10.pow Cyc10.z 6) (mat2MulCyc (mat2MulCyc fibF fibRInv) fibF)) ∧
  (mat2MulCyc (mat2MulCyc fibRInv fibF) fibRInv =
    mat2ScCyc (Cyc10.pow Cyc10.z 4) (mat2MulCyc (mat2MulCyc fibF fibR) fibF)) ∧
  (mat2MulCyc (mat2MulCyc fibSigma1 fibSigma2) fibSigma1 =
    mat2MulCyc (mat2MulCyc fibSigma2 fibSigma1) fibSigma2) ∧
  (∀ k : Nat, 1 ≤ k → mat2PowCyc fibWordW k ≠ mat2IdCyc)

def T6_MarkovCubicTree : Prop :=
  (∀ x y z : Int, 0 < x → x ≤ y → y < z → IsMarkov x y z →
    0 < 3 * x * y - z ∧ 3 * x * y - z < z) ∧
  (∀ x y z : Int, 0 < x → 0 < y → 0 < z → IsMarkov x y z →
    x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧ z % 3 ≠ 0) ∧
  (∀ x y z : Int, 0 < x → 0 < y → 0 < z → IsMarkov x y z →
    (x % 4 = 1 ∧ y % 4 = 1 ∧ z % 4 = 1) ∨
    (x % 4 = 2 ∧ y % 4 = 1 ∧ z % 4 = 1) ∨
    (x % 4 = 1 ∧ y % 4 = 2 ∧ z % 4 = 1) ∨
    (x % 4 = 1 ∧ y % 4 = 1 ∧ z % 4 = 2)) ∧
  (∀ k : Nat, IsMarkov 1 (fibNat (2 * k + 1)) (fibNat (2 * k + 3))) ∧
  (∀ k : Nat, IsMarkov 2 (pellNat (2 * k + 1)) (pellNat (2 * k + 3))) ∧
  (∀ x1 y1 x2 y2 z : Int, IsMarkov x1 y1 z → IsMarkov x2 y2 z →
    ∃ q : Int, (x1 * y2 - x2 * y1) * (x1 * y2 + x2 * y1) = z * q)

def T7_NonVacuityAndAdversarialRefutations : Prop :=
  (∃ (p X Y : Vec7),
    Vec7.normSq p = 1 ∧ Vec7.normSq X = 1 ∧ Vec7.normSq Y = 1 ∧
    Vec7.dot p X = 0 ∧ Vec7.dot p Y = 0 ∧ Vec7.dot X Y = 0 ∧
    Vec7.dot (Vec7.cross p X) Y = 0 ∧ Vec7.normSq (Vec7.s6Nijenhuis p X Y) = 16) ∧
  (¬ ∀ x y z : Oct, Oct.mul (Oct.mul x y) z = Oct.mul x (Oct.mul y z)) ∧
  (¬ ∀ u v : Sed, Sed.normSq (Sed.mul u v) = Sed.normSq u * Sed.normSq v) ∧
  (¬ ∃ k : Nat, 1 ≤ k ∧ mat2PowCyc fibWordW k = mat2IdCyc) ∧
  (let octMulBad (x y : Oct) : Oct :=
     let r := Oct.mul x y
     ⟨r.e0, r.e1, r.e2, r.e3, r.e4 - 2 * x.e1 * y.e2, r.e5, r.e6, r.e7⟩
   ∃ x y : Oct, Oct.normSq (octMulBad x y) ≠ Oct.normSq x * Oct.normSq y) ∧
  (let sameParity (x : Oct) : Prop :=
     x.e0 % 2 = x.e1 % 2 ∧ x.e0 % 2 = x.e2 % 2 ∧ x.e0 % 2 = x.e3 % 2 ∧
     x.e0 % 2 = x.e4 % 2 ∧ x.e0 % 2 = x.e5 % 2 ∧ x.e0 % 2 = x.e6 % 2 ∧
     x.e0 % 2 = x.e7 % 2
   ∃ x : Oct, sameParity x ∧ Oct.normSq x % 8 ≠ 0) ∧
  (let fibFBad : Mat2 Cyc10 := ⟨fibF.a00, Cyc10.neg fibF.a01, fibF.a10, fibF.a11⟩
   mat2MulCyc fibFBad fibFBad ≠ mat2IdCyc ∧
   mat3MulCyc (fibPentM2 fibFBad) (fibPentM1 fibFBad) ≠
     mat3MulCyc (fibPentR3 fibFBad) (mat3MulCyc (fibPentM1 fibFBad) (fibPentM2 fibFBad)))

def AllOctonionicaTheorems : Prop :=
  T1_OctonionsAndSedenions ∧
  T2_G2AndS6Nijenhuis ∧
  T3_AlbertJordan27D ∧
  T4_E8GolayLeechRamanujan ∧
  T5_FibonacciAnyonsUniversal ∧
  T6_MarkovCubicTree ∧
  T7_NonVacuityAndAdversarialRefutations

end

end Octonionica.Challenge
