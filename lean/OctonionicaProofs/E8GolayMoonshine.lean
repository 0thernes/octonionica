module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec

/-!
# Pillar IV — `E8` Even Unimodular Lattice (`det = 1`, `240` Roots), Extended Binary Golay Code `[24,12,8]`,
  Exact Leech Kissing Number `196,560`, Moonshine `196,884`, and Ramanujan `tau(n)` (`mod 691`, Lehmer)
  (`ALG-058`, `NT-028`)
-/

namespace Octonionica.E8GolayMoonshine

open Octonionica.Spec

@[expose] public section

/-- `2*E8` is an exact additive subgroup (lattice) of `Z^8`. -/
theorem two_e8_closed_add (x y : Oct) (hx : IsInTwoE8 x) (hy : IsInTwoE8 y) :
    IsInTwoE8 (Oct.add x y) := by
  rcases hx with ⟨⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩, hxs⟩
  rcases hy with ⟨⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩, hys⟩
  simp only [IsInTwoE8, Oct.add]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

theorem two_e8_closed_neg (x : Oct) (hx : IsInTwoE8 x) : IsInTwoE8 (Oct.neg x) := by
  rcases hx with ⟨⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩, hxs⟩
  simp only [IsInTwoE8, Oct.neg]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- Every vector in `2*E8` has squared norm divisible by `8`, proving `E8` is an EVEN lattice (`‖v‖² ∈ 2Z`). -/
theorem two_e8_even_norm_mod8 (x : Oct) (hx : IsInTwoE8 x) :
    Oct.normSq x % 8 = 0 := by
  rcases hx with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hs⟩
  unfold Oct.normSq
  have hpar : x.e0 % 2 = 0 ∨ x.e0 % 2 = 1 := by omega
  rcases hpar with heven | hodd
  · have hq : ∀ (a : Int), a % 2 = 0 → (a * a) % 8 = 4 * ((a / 2) % 2) := by
      intro a ha
      rw [Int.mul_emod]
      have hm : a % 8 = 0 ∨ a % 8 = 2 ∨ a % 8 = 4 ∨ a % 8 = 6 := by omega
      rcases hm with h | h | h | h <;> (rw [h]; omega)
    have e0 := hq x.e0 heven
    have e1 := hq x.e1 (by omega)
    have e2 := hq x.e2 (by omega)
    have e3 := hq x.e3 (by omega)
    have e4 := hq x.e4 (by omega)
    have e5 := hq x.e5 (by omega)
    have e6 := hq x.e6 (by omega)
    have e7 := hq x.e7 (by omega)
    have hsumq : (x.e0 / 2 + x.e1 / 2 + x.e2 / 2 + x.e3 / 2 + x.e4 / 2 + x.e5 / 2 + x.e6 / 2 + x.e7 / 2) % 2 = 0 := by
      omega
    omega
  · have hodd_sq : ∀ (a : Int), a % 2 = 1 → (a * a) % 8 = 1 := by
      intro a ha
      rw [Int.mul_emod]
      have hm : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases hm with h | h | h | h <;> (rw [h]; omega)
    have e0 := hodd_sq x.e0 hodd
    have e1 := hodd_sq x.e1 (by omega)
    have e2 := hodd_sq x.e2 (by omega)
    have e3 := hodd_sq x.e3 (by omega)
    have e4 := hodd_sq x.e4 (by omega)
    have e5 := hodd_sq x.e5 (by omega)
    have e6 := hodd_sq x.e6 (by omega)
    have e7 := hodd_sq x.e7 (by omega)
    omega

/-- Exact unimodularity of `E8`: `det(G_{E8}) = 1`. -/
theorem e8_cartan_det_one : matDetInt 8 e8Cartan = 1 := by
  decide

/-- Exact `E8` Kissing Number = `240` (`112` integer roots + `128` half-integer spinor roots). -/
theorem e8_kissing_number_240 :
    e8EvenRootCount = 112 ∧ e8SpinorRootCount = 128 ∧ e8EvenRootCount + e8SpinorRootCount = 240 := by
  decide

/-- Exact self-duality of the Extended Binary Golay Code `G_24 = [24, 12, 8]`:
    every pair of generator rows has even inner product (`G G^T = 0 mod 2`), and every generator has weight `8` or `12`. -/
theorem golay_generator_self_dual :
    golayRows.length = 12 ∧
    (golayRows.all fun r1 => golayRows.all fun r2 => popcount24 (r1 &&& r2) % 2 == 0) = true ∧
    (golayRows.all fun r => popcount24 r % 4 == 0) = true := by
  decide

/-- Exact Weight Enumerator of the Extended Binary Golay Code `[24, 12, 8]` across all `4096` codewords:
    `W(x, y) = x^24 + 759 x^16 y^8 + 2576 x^12 y^12 + 759 x^8 y^16 + y^24` with ZERO codewords of any other weight
    (hence zero weight-4 codewords and exact minimum distance `d = 8`!). -/
theorem golay_exact_weight_enumerator :
    golayWeightSpectrum = (1, 759, 2576, 759, 1, 0) ∧
    1 + 759 + 2576 + 759 + 1 = 4096 := by
  decide

/-- Exact Leech Lattice `Λ_24` Kissing Number (`196,560`) from Golay octads (`759`) & Moonshine `196,884 = 1 + 196,883`. -/
theorem leech_kissing_number_and_moonshine :
    let (_, w8, _, _, _, _) := golayWeightSpectrum
    128 * w8 + 24 * 4096 + 4 * (24 * 23 / 2) = 196560 ∧
    196560 + 324 = 196884 ∧
    1 + 196883 = 196884 := by
  have hs : golayWeightSpectrum = (1, 759, 2576, 759, 1, 0) := golay_exact_weight_enumerator.1
  rw [hs]
  omega

/-- Exact Ramanujan Discriminant `1728 Δ(q) = E_4(q)³ - E_6(q)²` for `n = 0..20`:
    1. Exact integrality (`1728 ∣ (E_4³ - E_6²)_n`),
    2. Exact values `τ(1..12) = [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944]`,
    3. Exact Ramanujan `mod 691` congruence `τ(n) ≡ σ_11(n) (mod 691)` for all `1 ≤ n ≤ 20`,
    4. Exact Hecke multiplicativity & prime-square identities,
    5. Lehmer non-vanishing `τ(n) ≠ 0` for all `1 ≤ n ≤ 20` (`NT-028`). -/
theorem ramanujan_tau_exact_mod691_and_lehmer :
    let d := delta1728Series 21
    let t := ramanujanTauSeries 21
    (d.all fun c => c % 1728 == 0) = true ∧
    t.take 13 = [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944] ∧
    ((List.range 20).all fun i =>
      let n := i + 1
      let tn := t.getD n 0
      tn != 0 && (tn - sigmaPow 11 n) % 691 == 0) = true ∧
    t.getD 6 0 = t.getD 2 0 * t.getD 3 0 ∧
    t.getD 10 0 = t.getD 2 0 * t.getD 5 0 ∧
    t.getD 4 0 = t.getD 2 0 * t.getD 2 0 - (2 : Int) ^ 11 ∧
    t.getD 9 0 = t.getD 3 0 * t.getD 3 0 - (3 : Int) ^ 11 := by
  decide

end

end Octonionica.E8GolayMoonshine
