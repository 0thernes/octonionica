module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import OctonionicaProofs.Spec

/-!
# Pillar IV — `2*E8` Even Unimodular Lattice (`Z`-Basis, `det = 1`, `240` Roots), Extended Binary
  Golay Code `[24,12,8]`, 24D Conway Leech Lattice `sqrt(8)*Lambda_24` (Additive Closure, Evenness,
  Rootlessness, 3-Shape Minimal-Shell Partition & Arithmetic Formula `196,560`), and Ramanujan
  `tau(n)` (Euler Product Identity, `mod 691`, Hecke Multiplicativity, Lehmer `1 ≤ n ≤ 20`)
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

private theorem isInTwoE8B_iff (x : Oct) : isInTwoE8B x = true ↔ IsInTwoE8 x := by
  cases x
  simp only [isInTwoE8B, IsInTwoE8, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hs⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hs⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hs⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hs⟩

/-- Explicit simple root basis `twoE8Basis` lies inside `{x ∈ 2*E8 : normSq x = 8}`,
    has exact Gram matrix `4 * e8Cartan`, and `det(e8Cartan) = 1` — linking `2*E8` directly to `e8Cartan`. -/
theorem two_e8_basis_gram_eq_cartan :
    twoE8Basis.length = 8 ∧
    (∀ v ∈ twoE8Basis, IsInTwoE8 v ∧ Oct.normSq v = 8) ∧
    twoE8BasisGram = e8CartanScaled4 ∧
    matDetInt 8 e8Cartan = 1 := by
  refine ⟨by decide, ?_, by decide, e8_cartan_det_one⟩
  have hall : (twoE8Basis.all fun v => isInTwoE8B v && (Oct.normSq v == 8)) = true := by decide
  intro v hv
  have hb := List.all_eq_true.mp hall v hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨(isInTwoE8B_iff v).mp hb.1, hb.2⟩

private theorem twoE8Comb_inj {c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7 : Int}
    (h : twoE8Comb c0 c1 c2 c3 c4 c5 c6 c7 = twoE8Comb d0 d1 d2 d3 d4 d5 d6 d7) :
    d0 = c0 ∧ d1 = c1 ∧ d2 = c2 ∧ d3 = c3 ∧ d4 = c4 ∧ d5 = c5 ∧ d6 = c6 ∧ d7 = c7 := by
  simp only [twoE8Comb, Oct.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hd0 : d0 = c0 := h7.symm
  subst hd0
  have hd6 : d6 = c6 := by omega
  subst hd6
  have hd5 : d5 = c5 := by omega
  subst hd5
  have hd4 : d4 = c4 := by omega
  subst hd4
  have hd3 : d3 = c3 := by omega
  subst hd3
  have hd2 : d2 = c2 := by omega
  subst hd2
  have hd7 : d7 = c7 := by omega
  have hd1 : d1 = c1 := by omega
  exact ⟨rfl, hd1, rfl, rfl, rfl, rfl, rfl, hd7⟩

/-- **True `Z`-Basis Spanning & Uniqueness Theorem for `2 * E8`:**
    An integer vector `x ∈ Z^8` lies in `2 * E8` IF AND ONLY IF there exist UNIQUE integer
    coordinates `(c0, ..., c7)` such that `x = twoE8Comb c0 c1 c2 c3 c4 c5 c6 c7`
    (the exact linear combination `∑ c_i • twoE8Basis[i]`). -/
theorem two_e8_basis_spans_uniquely (x : Oct) :
    IsInTwoE8 x ↔
      ∃ c0 c1 c2 c3 c4 c5 c6 c7 : Int,
        x = twoE8Comb c0 c1 c2 c3 c4 c5 c6 c7 ∧
        ∀ d0 d1 d2 d3 d4 d5 d6 d7 : Int,
          x = twoE8Comb d0 d1 d2 d3 d4 d5 d6 d7 →
          d0 = c0 ∧ d1 = c1 ∧ d2 = c2 ∧ d3 = c3 ∧ d4 = c4 ∧ d5 = c5 ∧ d6 = c6 ∧ d7 = c7 := by
  constructor
  · intro hx
    rcases x with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
    rcases hx with ⟨⟨p1, p2, p3, p4, p5, p6, p7⟩, hsum⟩
    simp only at p1 p2 p3 p4 p5 p6 p7 hsum
    have hpar : x0 % 2 = 0 ∨ x0 % 2 = 1 := by omega
    let c0 := x7
    let c1 := (-x0 + x1 + x2 + x3 + x4 + x5 + x6 + 7 * x7) / 4
    let c2 := (x2 + x3 + x4 + x5 + x6 + 5 * x7) / 2
    let c3 := (x3 + x4 + x5 + x6 + 4 * x7) / 2
    let c4 := (x4 + x5 + x6 + 3 * x7) / 2
    let c5 := (x5 + x6 + 2 * x7) / 2
    let c6 := (x6 + x7) / 2
    let c7 := (x0 + x1 + x2 + x3 + x4 + x5 + x6 + 5 * x7) / 4
    have hdiv1 : (-x0 + x1 + x2 + x3 + x4 + x5 + x6 + 7 * x7) % 4 = 0 := by rcases hpar with h | h <;> omega
    have hdiv2 : (x2 + x3 + x4 + x5 + x6 + 5 * x7) % 2 = 0 := by rcases hpar with h | h <;> omega
    have hdiv3 : (x3 + x4 + x5 + x6 + 4 * x7) % 2 = 0 := by rcases hpar with h | h <;> omega
    have hdiv4 : (x4 + x5 + x6 + 3 * x7) % 2 = 0 := by rcases hpar with h | h <;> omega
    have hdiv5 : (x5 + x6 + 2 * x7) % 2 = 0 := by rcases hpar with h | h <;> omega
    have hdiv6 : (x6 + x7) % 2 = 0 := by rcases hpar with h | h <;> omega
    have hdiv7 : (x0 + x1 + x2 + x3 + x4 + x5 + x6 + 5 * x7) % 4 = 0 := by rcases hpar with h | h <;> omega
    have heq : Oct.mk x0 x1 x2 x3 x4 x5 x6 x7 = twoE8Comb c0 c1 c2 c3 c4 c5 c6 c7 := by
      simp only [twoE8Comb, Oct.mk.injEq, c0, c1, c2, c3, c4, c5, c6, c7]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, heq, fun d0 d1 d2 d3 d4 d5 d6 d7 hd => twoE8Comb_inj (heq.symm.trans hd)⟩
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl, _⟩
    simp only [IsInTwoE8, twoE8Comb]
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩

private theorem list_nodup_map {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | hd :: tl, h => by
    rcases List.nodup_cons.mp h with ⟨hnotin, htl⟩
    refine List.nodup_cons.mpr ⟨?_, list_nodup_map f hinj htl⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyEq⟩
    have hEq := hinj y hd hyEq
    subst hEq
    exact hnotin hy

private theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | hd :: tl, h => by
    rcases List.nodup_cons.mp h with ⟨hnotin, htl⟩
    simp only [List.filter]
    cases p hd
    · exact list_nodup_filter p htl
    · refine List.nodup_cons.mpr ⟨?_, list_nodup_filter p htl⟩
      intro hmem
      exact hnotin (List.mem_filter.mp hmem).1

private theorem list_nodup_map_cons (c : Int) {L : List (List Int)} (h : L.Nodup) :
    (L.map (fun t => c :: t)).Nodup :=
  list_nodup_map (fun t => c :: t) (fun _ _ hEq => by injection hEq) h

private theorem enumOddTuples_nodup : ∀ k : Nat, (enumOddTuples k).Nodup
  | 0 => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | k + 1 => by
    unfold enumOddTuples
    refine List.nodup_append.mpr ⟨list_nodup_map_cons (-1) (enumOddTuples_nodup k),
      list_nodup_map_cons 1 (enumOddTuples_nodup k), ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨tx, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨ty, _, rfl⟩
    injection hxy with hc
    omega

private theorem enumEvenTuples_nodup : ∀ k r : Nat, (enumEvenTuples k r).Nodup
  | 0, 0 => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | 0, _ + 1 => List.nodup_nil
  | k + 1, 0 => list_nodup_map_cons 0 (enumEvenTuples_nodup k 0)
  | k + 1, r + 1 => by
    unfold enumEvenTuples
    have h1 := list_nodup_map_cons (-2) (enumEvenTuples_nodup k r)
    have h2 := list_nodup_map_cons 0 (enumEvenTuples_nodup k (r + 1))
    have h3 := list_nodup_map_cons 2 (enumEvenTuples_nodup k r)
    have h12 : ((enumEvenTuples k r).map (fun t => (-2 : Int) :: t) ++
                (enumEvenTuples k (r + 1)).map (fun t => (0 : Int) :: t)).Nodup := by
      refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      injection hxy with hc; omega
    refine List.nodup_append.mpr ⟨h12, h3, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx with hx1 | hx2
    · rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩; injection hxy with hc; omega
    · rcases List.mem_map.mp hx2 with ⟨_, _, rfl⟩; injection hxy with hc; omega

private def nz (c : Int) : Nat := if c = 0 then 0 else 1

private def countNz : List Int → Nat
  | [] => 0
  | c :: tl => nz c + countNz tl

private theorem enumOddTuples_spec : ∀ (k : Nat) (l : List Int),
    l ∈ enumOddTuples k → l.length = k ∧ ∀ c ∈ l, c = -1 ∨ c = 1
  | 0, l, hl => by
    simp only [enumOddTuples, List.mem_singleton] at hl
    subst hl; exact ⟨rfl, fun _ h => by cases h⟩
  | k + 1, l, hl => by
    unfold enumOddTuples at hl
    rcases List.mem_append.mp hl with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨tl, htl, rfl⟩
      rcases enumOddTuples_spec k tl htl with ⟨hlen, hall⟩
      refine ⟨by simpa using hlen, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inl rfl
      · exact hall c hmem
    · rcases List.mem_map.mp h2 with ⟨tl, htl, rfl⟩
      rcases enumOddTuples_spec k tl htl with ⟨hlen, hall⟩
      refine ⟨by simpa using hlen, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inr rfl
      · exact hall c hmem

private theorem enumEvenTuples_spec : ∀ (k r : Nat) (l : List Int),
    l ∈ enumEvenTuples k r → l.length = k ∧ countNz l = r ∧ ∀ c ∈ l, c = -2 ∨ c = 0 ∨ c = 2
  | 0, 0, l, hl => by
    simp only [enumEvenTuples, List.mem_singleton] at hl
    subst hl; exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | 0, _ + 1, _, hl => by cases hl
  | k + 1, 0, l, hl => by
    rcases List.mem_map.mp hl with ⟨tl, htl, rfl⟩
    rcases enumEvenTuples_spec k 0 tl htl with ⟨hlen, hnz, hall⟩
    refine ⟨by simpa using hlen, by simp [countNz, nz, hnz], fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact Or.inr (Or.inl rfl)
    · exact hall c hmem
  | k + 1, r + 1, l, hl => by
    unfold enumEvenTuples at hl
    rcases List.mem_append.mp hl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨tl, htl, rfl⟩
        rcases enumEvenTuples_spec k r tl htl with ⟨hlen, hnz, hall⟩
        refine ⟨by simpa using hlen, by simp [countNz, nz, hnz]; omega, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact Or.inl rfl
        · exact hall c hmem
      · rcases List.mem_map.mp h2 with ⟨tl, htl, rfl⟩
        rcases enumEvenTuples_spec k (r + 1) tl htl with ⟨hlen, hnz, hall⟩
        refine ⟨by simpa using hlen, by simp [countNz, nz, hnz], fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact hall c hmem
    · rcases List.mem_map.mp h3 with ⟨tl, htl, rfl⟩
      rcases enumEvenTuples_spec k r tl htl with ⟨hlen, hnz, hall⟩
      refine ⟨by simpa using hlen, by simp [countNz, nz, hnz]; omega, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inr (Or.inr rfl)
      · exact hall c hmem

private theorem octOfList_inj_len8 {l1 l2 : List Int} (h1 : l1.length = 8) (h2 : l2.length = 8)
    (heq : octOfList l1 = octOfList l2) : l1 = l2 := by
  match l1, h1, l2, h2 with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp only [octOfList] at heq
    injection heq; subst_vars; rfl

private theorem list_nodup_map_len8 {L : List (List Int)} (hnd : L.Nodup)
    (hlen : ∀ l ∈ L, l.length = 8) : (L.map octOfList).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotin, htl_nd⟩
    refine List.nodup_cons.mpr ⟨?_, ih htl_nd (fun l hl => hlen l (List.mem_cons_of_mem hd hl))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyEq⟩
    have hEq := octOfList_inj_len8 (hlen y (List.mem_cons_of_mem hd hy)) (hlen hd (List.mem_cons_self ..)) hyEq
    subst hEq
    exact hnotin hy

private theorem int_sq_le_8 (a : Int) (h : a * a ≤ 8) :
    a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by
  have hhi : a ≤ 2 := by
    if h3 : 3 ≤ a then
      have hprod : 0 ≤ (a - 3) * (a + 3) := Int.mul_nonneg (by omega) (by omega)
      have hsq : a * a = (a - 3) * (a + 3) + 9 := by grind
      omega
    else omega
  have hlo : -2 ≤ a := by
    if h3 : a ≤ -3 then
      have hprod : 0 ≤ (-a - 3) * (-a + 3) := Int.mul_nonneg (by omega) (by omega)
      have hsq : a * a = (-a - 3) * (-a + 3) + 9 := by grind
      omega
    else omega
  omega

private theorem mem_enumOddTuples : ∀ (k : Nat) (l : List Int),
    l.length = k → (∀ c ∈ l, c = -1 ∨ c = 1) → l ∈ enumOddTuples k
  | 0, [], _, _ => by simp [enumOddTuples]
  | 0, _ :: _, hlen, _ => by cases hlen
  | _ + 1, [], hlen, _ => by cases hlen
  | k + 1, c :: tl, hlen, hmem => by
    have htl_len : tl.length = k := by simpa using hlen
    have htl_mem : tl ∈ enumOddTuples k :=
      mem_enumOddTuples k tl htl_len (fun x hx => hmem x (List.mem_cons_of_mem c hx))
    rcases hmem c (List.mem_cons_self ..) with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨tl, htl_mem, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨tl, htl_mem, rfl⟩)

private theorem mem_enumEvenTuples : ∀ (k r : Nat) (l : List Int),
    l.length = k → countNz l = r → (∀ c ∈ l, c = -2 ∨ c = 0 ∨ c = 2) → l ∈ enumEvenTuples k r
  | 0, 0, [], _, _, _ => by simp [enumEvenTuples]
  | 0, _ + 1, [], _, hnz, _ => by simp [countNz] at hnz
  | 0, _, _ :: _, hlen, _, _ => by cases hlen
  | _ + 1, _, [], hlen, _, _ => by cases hlen
  | k + 1, 0, c :: tl, hlen, hnz, hmem => by
    have hc : c = 0 := by
      simp only [countNz, nz] at hnz
      split at hnz <;> omega
    subst hc
    have htl_nz : countNz tl = 0 := by simpa [countNz, nz] using hnz
    have htl := mem_enumEvenTuples k 0 tl (by simpa using hlen) htl_nz
      (fun x hx => hmem x (List.mem_cons_of_mem 0 hx))
    exact List.mem_map.mpr ⟨tl, htl, rfl⟩
  | k + 1, r + 1, c :: tl, hlen, hnz, hmem => by
    have htl_len : tl.length = k := by simpa using hlen
    have htl_all : ∀ x ∈ tl, x = -2 ∨ x = 0 ∨ x = 2 := fun x hx => hmem x (List.mem_cons_of_mem c hx)
    rcases hmem c (List.mem_cons_self ..) with rfl | rfl | rfl
    · have htl_nz : countNz tl = r := by simp [countNz, nz] at hnz; omega
      have htl := mem_enumEvenTuples k r tl htl_len htl_nz htl_all
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨tl, htl, rfl⟩))
    · have htl_nz : countNz tl = r + 1 := by simp [countNz, nz] at hnz; omega
      have htl := mem_enumEvenTuples k (r + 1) tl htl_len htl_nz htl_all
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨tl, htl, rfl⟩))
    · have htl_nz : countNz tl = r := by simp [countNz, nz] at hnz; omega
      have htl := mem_enumEvenTuples k r tl htl_len htl_nz htl_all
      exact List.mem_append_right _ (List.mem_map.mpr ⟨tl, htl, rfl⟩)

private theorem twoE8EvenShell_len : twoE8EvenShell.length = 112 := by
  unfold twoE8EvenShell
  rw [List.length_map]
  decide

private theorem twoE8OddShell_len : twoE8OddShell.length = 128 := by
  have hsplit : enumOddTuples 8 =
      (enumOddTuples 7).map (fun t => (-1 : Int) :: t) ++
      (enumOddTuples 7).map (fun t => (1 : Int) :: t) := rfl
  unfold twoE8OddShell
  rw [hsplit, List.map_append, List.filter_append, List.length_append]
  have h1 : (((enumOddTuples 7).map (fun t => (-1 : Int) :: t)).map octOfList |>.filter isInTwoE8B).length = 64 := by decide
  have h2 : (((enumOddTuples 7).map (fun t => (1 : Int) :: t)).map octOfList |>.filter isInTwoE8B).length = 64 := by decide
  rw [h1, h2]

/-- **Exact Lattice Enumeration of the `2*E8` Minimal Shell (`240` pairwise-distinct roots):**
    Proves directly against `IsInTwoE8` and `Oct.normSq` (not closed forms) that `twoE8MinimalShell`
    has length `240`, has no duplicates (`Nodup`), and coincides element-for-element with
    `{x : Oct | IsInTwoE8 x ∧ Oct.normSq x = 8}`! -/
theorem two_e8_minimal_shell_exact_240 :
    twoE8MinimalShell.length = 240 ∧
    twoE8MinimalShell.Nodup ∧
    (∀ x : Oct, x ∈ twoE8MinimalShell ↔ (IsInTwoE8 x ∧ Oct.normSq x = 8)) := by
  have hlen : twoE8MinimalShell.length = 240 := by
    unfold twoE8MinimalShell
    rw [List.length_append, twoE8EvenShell_len, twoE8OddShell_len]
  have heven_nd : twoE8EvenShell.Nodup :=
    list_nodup_map_len8 (enumEvenTuples_nodup 8 2) (fun l hl => (enumEvenTuples_spec 8 2 l hl).1)
  have hodd_nd : twoE8OddShell.Nodup :=
    list_nodup_filter _ (list_nodup_map_len8 (enumOddTuples_nodup 8) (fun l hl => (enumOddTuples_spec 8 l hl).1))
  have heven_e0 : ∀ v ∈ twoE8EvenShell, v.e0 % 2 = 0 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
    rcases enumEvenTuples_spec 8 2 l hl with ⟨hl8, _, hall⟩
    match l, hl8 with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
      have ha0 := hall a0 (List.mem_cons_self ..)
      rcases ha0 with rfl | rfl | rfl <;> simp [octOfList]
  have hodd_e0 : ∀ v ∈ twoE8OddShell, v.e0 % 2 = 1 := by
    intro v hv
    rcases List.mem_map.mp (List.mem_filter.mp hv).1 with ⟨l, hl, rfl⟩
    rcases enumOddTuples_spec 8 l hl with ⟨hl8, hall⟩
    match l, hl8 with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
      have ha0 := hall a0 (List.mem_cons_self ..)
      rcases ha0 with rfl | rfl <;> simp [octOfList]
  have hnodup : twoE8MinimalShell.Nodup := by
    unfold twoE8MinimalShell
    refine List.nodup_append.mpr ⟨heven_nd, hodd_nd, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h0 := heven_e0 x hx
    have h1 := hodd_e0 x hy
    omega
  refine ⟨hlen, hnodup, ?_⟩
  intro x
  constructor
  · intro hx
    rcases List.mem_append.mp hx with hev | hodd
    · rcases List.mem_map.mp hev with ⟨l, hl, rfl⟩
      rcases enumEvenTuples_spec 8 2 l hl with ⟨hl8, hnz, hall⟩
      match l, hl8 with
      | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
        have hmem : ∀ c ∈ [a0, a1, a2, a3, a4, a5, a6, a7], c = -2 ∨ c = 0 ∨ c = 2 := hall
        have c0 := hmem a0 (by simp); have c1 := hmem a1 (by simp)
        have c2 := hmem a2 (by simp); have c3 := hmem a3 (by simp)
        have c4 := hmem a4 (by simp); have c5 := hmem a5 (by simp)
        have c6 := hmem a6 (by simp); have c7 := hmem a7 (by simp)
        have hsq4 : ∀ c : Int, (c = -2 ∨ c = 0 ∨ c = 2) → c * c = 4 * (nz c : Int) := by
          intro c hc; rcases hc with rfl | rfl | rfl <;> decide
        have hmod4 : ∀ c : Int, (c = -2 ∨ c = 0 ∨ c = 2) →
            (c % 2 = 0 ∧ ∃ q : Int, c = 4 * q + 2 * (nz c : Int)) := by
          intro c hc
          rcases hc with rfl | rfl | rfl
          · exact ⟨by decide, -1, by decide⟩
          · exact ⟨by decide, 0, by decide⟩
          · exact ⟨by decide, 0, by decide⟩
        simp only [countNz] at hnz
        have ⟨p0, q0, m0⟩ := hmod4 a0 c0; have ⟨p1, q1, m1⟩ := hmod4 a1 c1
        have ⟨p2, q2, m2⟩ := hmod4 a2 c2; have ⟨p3, q3, m3⟩ := hmod4 a3 c3
        have ⟨p4, q4, m4⟩ := hmod4 a4 c4; have ⟨p5, q5, m5⟩ := hmod4 a5 c5
        have ⟨p6, q6, m6⟩ := hmod4 a6 c6; have ⟨p7, q7, m7⟩ := hmod4 a7 c7
        have hq0 := hsq4 a0 c0; have hq1 := hsq4 a1 c1; have hq2 := hsq4 a2 c2; have hq3 := hsq4 a3 c3
        have hq4 := hsq4 a4 c4; have hq5 := hsq4 a5 c5; have hq6 := hsq4 a6 c6; have hq7 := hsq4 a7 c7
        clear c0 c1 c2 c3 c4 c5 c6 c7 hall hmem hsq4 hmod4
        constructor
        · simp only [octOfList, IsInTwoE8]
          refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
        · simp only [octOfList, Oct.normSq]
          omega
    · rcases List.mem_filter.mp hodd with ⟨hmap, hpred⟩
      refine ⟨(isInTwoE8B_iff x).mp hpred, ?_⟩
      rcases List.mem_map.mp hmap with ⟨l, hl, rfl⟩
      rcases enumOddTuples_spec 8 l hl with ⟨hl8, hall⟩
      match l, hl8 with
      | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
        have hsq1 : ∀ c : Int, (c = -1 ∨ c = 1) → c * c = 1 := by
          intro c hc; rcases hc with rfl | rfl <;> decide
        have c0 := hsq1 a0 (hall a0 (by simp)); have c1 := hsq1 a1 (hall a1 (by simp))
        have c2 := hsq1 a2 (hall a2 (by simp)); have c3 := hsq1 a3 (hall a3 (by simp))
        have c4 := hsq1 a4 (hall a4 (by simp)); have c5 := hsq1 a5 (hall a5 (by simp))
        have c6 := hsq1 a6 (hall a6 (by simp)); have c7 := hsq1 a7 (hall a7 (by simp))
        simp only [octOfList, Oct.normSq]
        omega
  · rintro ⟨h2e8, hnsq⟩
    have h2e8_copy := h2e8
    rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases h2e8 with ⟨⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩, _⟩
    simp only at hp1 hp2 hp3 hp4 hp5 hp6 hp7
    have s0 := int_sq_nonneg a0; have s1 := int_sq_nonneg a1; have s2 := int_sq_nonneg a2
    have s3 := int_sq_nonneg a3; have s4 := int_sq_nonneg a4; have s5 := int_sq_nonneg a5
    have s6 := int_sq_nonneg a6; have s7 := int_sq_nonneg a7
    simp only [Oct.normSq] at hnsq
    have r0 := int_sq_le_8 a0 (by omega); have r1 := int_sq_le_8 a1 (by omega)
    have r2 := int_sq_le_8 a2 (by omega); have r3 := int_sq_le_8 a3 (by omega)
    have r4 := int_sq_le_8 a4 (by omega); have r5 := int_sq_le_8 a5 (by omega)
    have r6 := int_sq_le_8 a6 (by omega); have r7 := int_sq_le_8 a7 (by omega)
    have hpar : a0 % 2 = 0 ∨ a0 % 2 = 1 := by omega
    have hevenOf : ∀ c : Int, (c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2) → c % 2 = 0 →
        c = -2 ∨ c = 0 ∨ c = 2 := by intro c hr hp; rcases hr with rfl|rfl|rfl|rfl|rfl <;> omega
    have hoddOf : ∀ c : Int, (c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2) → c % 2 = 1 →
        c = -1 ∨ c = 1 := by intro c hr hp; rcases hr with rfl|rfl|rfl|rfl|rfl <;> omega
    rcases hpar with hev | hodd
    · have e0 := hevenOf a0 r0 hev
      have e1 := hevenOf a1 r1 (by rw [← hp1]; exact hev)
      have e2 := hevenOf a2 r2 (by rw [← hp2]; exact hev)
      have e3 := hevenOf a3 r3 (by rw [← hp3]; exact hev)
      have e4 := hevenOf a4 r4 (by rw [← hp4]; exact hev)
      have e5 := hevenOf a5 r5 (by rw [← hp5]; exact hev)
      have e6 := hevenOf a6 r6 (by rw [← hp6]; exact hev)
      have e7 := hevenOf a7 r7 (by rw [← hp7]; exact hev)
      clear r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 hevenOf hoddOf
      have hsq4 : ∀ c : Int, (c = -2 ∨ c = 0 ∨ c = 2) → c * c = 4 * (nz c : Int) := by
        intro c hc; rcases hc with rfl | rfl | rfl <;> decide
      have hnz : countNz [a0, a1, a2, a3, a4, a5, a6, a7] = 2 := by
        simp only [countNz]
        have q0 := hsq4 a0 e0; have q1 := hsq4 a1 e1; have q2 := hsq4 a2 e2; have q3 := hsq4 a3 e3
        have q4 := hsq4 a4 e4; have q5 := hsq4 a5 e5; have q6 := hsq4 a6 e6; have q7 := hsq4 a7 e7
        clear e0 e1 e2 e3 e4 e5 e6 e7 hsq4 h2e8_copy hp1 hp2 hp3 hp4 hp5 hp6 hp7 hev
        omega
      have hmemL : [a0, a1, a2, a3, a4, a5, a6, a7] ∈ enumEvenTuples 8 2 := by
        refine mem_enumEvenTuples 8 2 [a0, a1, a2, a3, a4, a5, a6, a7] rfl hnz ?_
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hmemL, rfl⟩)
    · have o0 := hoddOf a0 r0 hodd
      have o1 := hoddOf a1 r1 (by rw [← hp1]; exact hodd)
      have o2 := hoddOf a2 r2 (by rw [← hp2]; exact hodd)
      have o3 := hoddOf a3 r3 (by rw [← hp3]; exact hodd)
      have o4 := hoddOf a4 r4 (by rw [← hp4]; exact hodd)
      have o5 := hoddOf a5 r5 (by rw [← hp5]; exact hodd)
      have o6 := hoddOf a6 r6 (by rw [← hp6]; exact hodd)
      have o7 := hoddOf a7 r7 (by rw [← hp7]; exact hodd)
      clear r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 hevenOf hoddOf
      have hmemL : [a0, a1, a2, a3, a4, a5, a6, a7] ∈ enumOddTuples 8 := by
        refine mem_enumOddTuples 8 [a0, a1, a2, a3, a4, a5, a6, a7] rfl ?_
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hb : isInTwoE8B ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ = true := (isInTwoE8B_iff _).mpr h2e8_copy
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hmemL, rfl⟩, hb⟩)

/-- Closed-form binomial/parity counts `4*C(8,2) = 112` and `2^7 = 128` (`112 + 128 = 240`).
    See `two_e8_minimal_shell_exact_240` above for the full element-by-element lattice enumeration! -/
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

/-- Arithmetic check of Conway's minimal-vector formula `128 * 759 + 24 * 4096 + 4 * 276 = 196,560`
    and `196,560 + 324 = 196,884 = 1 + 196,883`, using the kernel-computed Golay octad count `759`
    (the Leech lattice `Λ_24`, the modular `j`-function, and the Monster group are not formalized here). -/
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

private theorem ramanujanTauSeries_21_val :
    ramanujanTauSeries 21 =
      [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920,
       534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760] := by
  decide

/-- Exact equality of the Eisenstein discriminant `(E_4(q)^3 - E_6(q)^2) / 1728` and
    Ramanujan's Euler product `q * ∏_{m≥1} (1 - q^m)^24` through `q^20` (zero axioms). -/
theorem ramanujan_tau_eq_euler_product_20 :
    ramanujanTauSeries 21 = ramanujanEulerSeries 21 := by
  have htau := ramanujanTauSeries_21_val
  have s1  : iterNat 24 (polyMulOneMinusQPow 21 1)  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] =
      [1, -24, 276, -2024, 10626, -42504, 134596, -346104, 735471, -1307504, 1961256, -2496144, 2704156, -2496144, 1961256, -1307504, 735471, -346104, 134596, -42504, 10626] := by decide
  have s2  : iterNat 24 (polyMulOneMinusQPow 21 2)  [1, -24, 276, -2024, 10626, -42504, 134596, -346104, 735471, -1307504, 1961256, -2496144, 2704156, -2496144, 1961256, -1307504, 735471, -346104, 134596, -42504, 10626] =
      [1, -24, 252, -1448, 4278, -552, -46276, 163944, -110055, -890560, 2841696, -1099584, -12482928, 28204992, 5146848, -119174592, 160104564, 173555424, -729510320, 419089440, 1466770536] := by decide
  have s3  : iterNat 24 (polyMulOneMinusQPow 21 3)  [1, -24, 252, -1448, 4278, -552, -46276, 163944, -110055, -890560, 2841696, -1099584, -12482928, 28204992, 5146848, -119174592, 160104564, 173555424, -729510320, 419089440, 1466770536] =
      [1, -24, 252, -1472, 4854, -6600, -11248, 54648, -27255, -181608, 136344, 879336, -940286, -3660864, 4956684, 12854792, -17851680, -47279352, 57836812, 166571520, -164535606] := by decide
  have s4  : iterNat 24 (polyMulOneMinusQPow 21 4)  [1, -24, 252, -1472, 4854, -6600, -11248, 54648, -27255, -181608, 136344, 879336, -940286, -3660864, 4956684, 12854792, -17851680, -47279352, 57836812, 166571520, -164535606] =
      [1, -24, 252, -1472, 4830, -6024, -17296, 89976, -143475, -29832, 475848, -838488, 1051514, -1075296, -1930068, 9812904, -12621066, 3560952, 1951044, -25495776, 111085998] := by decide
  have s5  : iterNat 24 (polyMulOneMinusQPow 21 5)  [1, -24, 252, -1472, 4830, -6024, -17296, 89976, -143475, -29832, 475848, -838488, 1051514, -1075296, -1930068, 9812904, -12621066, 3560952, 1951044, -25495776, 111085998] =
      [1, -24, 252, -1472, 4830, -6048, -16720, 83928, -108147, -145752, 620700, -430008, -1038358, 1961832, 118980, -3272096, 2777526, 2647944, -8861624, 2816304, 19113552] := by decide
  have s6  : iterNat 24 (polyMulOneMinusQPow 21 6)  [1, -24, 252, -1472, 4830, -6048, -16720, 83928, -108147, -145752, 620700, -430008, -1038358, 1961832, 118980, -3272096, 2777526, 2647944, -8861624, 2816304, 19113552] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84504, -114195, -110424, 504780, -284856, -636802, -59064, 2784060, -180320, -10786194, 11298888, 11442224, -21054960, -14100588] := by decide
  have s7  : iterNat 24 (polyMulOneMinusQPow 21 7)  [1, -24, 252, -1472, 4830, -6048, -16744, 84504, -114195, -110424, 504780, -284856, -636802, -59064, 2784060, -180320, -10786194, 11298888, 11442224, -21054960, -14100588] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113619, -116472, 540108, -400776, -491650, 342792, 756240, 2553736, -8066466, -1222104, 19611848, -7440960, -17304396] := by decide
  have s8  : iterNat 24 (polyMulOneMinusQPow 21 8)  [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113619, -116472, 540108, -400776, -491650, 342792, 756240, 2553736, -8066466, -1222104, 19611848, -7440960, -17304396] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115896, 534060, -365448, -607570, 487944, 1158096, 526216, -5339334, 1566600, 6718808, 1771392, -4171716] := by decide
  have s9  : iterNat 24 (polyMulOneMinusQPow 21 9)  [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115896, 534060, -365448, -607570, 487944, 1158096, 526216, -5339334, 1566600, 6718808, 1771392, -4171716] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534636, -371496, -572242, 372024, 1303248, 928072, -7366854, 4294032, 9500588, -11052672, 4668588] := by decide
  have s10 : iterNat 24 (polyMulOneMinusQPow 21 10) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534636, -371496, -572242, 372024, 1303248, 928072, -7366854, 4294032, 9500588, -11052672, 4668588] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370920, -578290, 407352, 1187328, 1073224, -6964998, 2266512, 12228020, -8270592, -8162400] := by decide
  have s11 : iterNat 24 (polyMulOneMinusQPow 21 11) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370920, -578290, 407352, 1187328, 1073224, -6964998, 2266512, 12228020, -8270592, -8162400] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577714, 401304, 1222656, 957304, -6819846, 2668368, 10200500, -5543160, -5380320] := by decide
  have s12 : iterNat 24 (polyMulOneMinusQPow 21 12) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577714, 401304, 1222656, 957304, -6819846, 2668368, 10200500, -5543160, -5380320] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401880, 1216608, 992632, -6935766, 2813520, 10602356, -7570680, -2652888] := by decide
  have s13 : iterNat 24 (polyMulOneMinusQPow 21 13) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401880, 1216608, 992632, -6935766, 2813520, 10602356, -7570680, -2652888] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217184, 986584, -6900438, 2697600, 10747508, -7168824, -4680408] := by decide
  have s14 : iterNat 24 (polyMulOneMinusQPow 21 14) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217184, 986584, -6900438, 2697600, 10747508, -7168824, -4680408] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987160, -6906486, 2732928, 10631588, -7023672, -4278552] := by decide
  have s15 : iterNat 24 (polyMulOneMinusQPow 21 15) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987160, -6906486, 2732928, 10631588, -7023672, -4278552] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905910, 2726880, 10666916, -7139592, -4133400] := by decide
  have s16 : iterNat 24 (polyMulOneMinusQPow 21 16) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905910, 2726880, 10666916, -7139592, -4133400] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727456, 10660868, -7104264, -4249320] := by decide
  have s17 : iterNat 24 (polyMulOneMinusQPow 21 17) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727456, 10660868, -7104264, -4249320] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661444, -7110312, -4213992] := by decide
  have s18 : iterNat 24 (polyMulOneMinusQPow 21 18) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661444, -7110312, -4213992] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109736, -4220040] := by decide
  have s19 : iterNat 24 (polyMulOneMinusQPow 21 19) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109736, -4220040] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219464] := by decide
  have s20 : iterNat 24 (polyMulOneMinusQPow 21 20) [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219464] =
      [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488] := by decide
  have hrange : List.range 20 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] := by decide
  have hinit : (1 : Int) :: List.replicate 20 0 = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
  rw [htau]
  unfold ramanujanEulerSeries
  dsimp only
  rw [hrange, hinit]
  simp only [List.foldl_cons, List.foldl_nil, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
             s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
  decide

-- ============================================================================
-- ACTUAL 24-DIMENSIONAL CONWAY LEECH LATTICE `sqrt(8) * Lambda_24 ⊂ Z^24`
-- ============================================================================

private def popN : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, v => (v &&& 1) + popN k (v >>> 1)

private theorem popcount24_go_eq (k v acc : Nat) :
    popcount24.go k v acc = acc + popN k v := by
  induction k generalizing v acc with
  | zero => simp [popcount24.go, popN]
  | succ k ih =>
    simp only [popcount24.go, popN]
    rw [ih]
    omega

private theorem popcount24_eq_popN (x : Nat) : popcount24 x = popN 24 x := by
  unfold popcount24
  rw [popcount24_go_eq]
  omega

private theorem and_one_eq_ite_testBit (x : Nat) :
    (x &&& 1) = if x.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  by_cases h : x % 2 = 1
  · simp [h]
  · simp [h]; omega

private theorem popN_xor_and_mod2 (k a b r : Nat) :
    popN k ((a ^^^ b) &&& r) % 2 = (popN k (a &&& r) + popN k (b &&& r)) % 2 := by
  induction k generalizing a b r with
  | zero => rfl
  | succ k ih =>
    simp only [popN]
    have hshift : (((a ^^^ b) &&& r) >>> 1) = (((a >>> 1) ^^^ (b >>> 1)) &&& (r >>> 1)) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_xor]
    have hshiftA : ((a &&& r) >>> 1) = ((a >>> 1) &&& (r >>> 1)) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_and]
    have hshiftB : ((b &&& r) >>> 1) = ((b >>> 1) &&& (r >>> 1)) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_and]
    have hbit : (((a ^^^ b) &&& r) &&& 1) % 2 = (((a &&& r) &&& 1) + ((b &&& r) &&& 1)) % 2 := by
      rw [and_one_eq_ite_testBit, and_one_eq_ite_testBit, and_one_eq_ite_testBit]
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases a.testBit 0 <;> cases b.testBit 0 <;> cases r.testBit 0 <;> decide
    rw [hshift, hshiftA, hshiftB]
    have hih := ih (a >>> 1) (b >>> 1) (r >>> 1)
    omega

private theorem popN_and_xor_mod2 (k u r1 r2 : Nat) :
    popN k (u &&& (r1 ^^^ r2)) % 2 = (popN k (u &&& r1) + popN k (u &&& r2)) % 2 := by
  have h1 : u &&& (r1 ^^^ r2) = (r1 ^^^ r2) &&& u := Nat.and_comm _ _
  have h2 : u &&& r1 = r1 &&& u := Nat.and_comm _ _
  have h3 : u &&& r2 = r2 &&& u := Nat.and_comm _ _
  rw [h1, h2, h3]
  exact popN_xor_and_mod2 k r1 r2 u

private theorem popN_zero (k : Nat) : popN k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popN, ih]

private theorem testBit_one_succ (n : Nat) : (1 : Nat).testBit (n + 1) = false := by
  apply Nat.testBit_lt_two_pow
  have h : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

private theorem popN_and_pow2 (k : Nat) (j : Nat) (hj : j < k) (u : Nat) :
    popN k (u &&& (1 <<< j)) = if u.testBit j then 1 else 0 := by
  induction k generalizing j u with
  | zero => omega
  | succ k ih =>
    simp only [popN]
    cases j with
    | zero =>
      have h0 : (u &&& (1 <<< 0)) >>> 1 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit, Nat.sub_zero]
        have h1 : (1 : Nat).testBit (1 + i) = false := by rw [Nat.add_comm 1 i]; exact testBit_one_succ i
        simp [h1]
      have h1 : (u &&& (1 <<< 0)) &&& 1 = u &&& 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp
      rw [h0, popN_zero, Nat.add_zero, h1]
      exact and_one_eq_ite_testBit u
    | succ j' =>
      have hb0 : (u &&& (1 <<< (j' + 1))) &&& 1 = 0 := by
        rw [and_one_eq_ite_testBit]
        simp
      have hsh : (u &&& (1 <<< (j' + 1))) >>> 1 = (u >>> 1) &&& (1 <<< j') := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft]
        by_cases hi : j' ≤ i
        · have h1 : j' + 1 ≤ 1 + i := by omega
          have h2 : 1 + i - (j' + 1) = i - j' := by omega
          simp [hi, h1, h2]
        · have h1 : ¬ (j' + 1 ≤ 1 + i) := by omega
          simp [hi, h1]
      rw [hb0, Nat.zero_add, hsh, ih j' (by omega) (u >>> 1)]
      have htb : (u >>> 1).testBit j' = u.testBit (j' + 1) := by
        rw [Nat.testBit_shiftRight]; congr 1; omega
      rw [htb]

/-- Extended Golay parity-check space is closed under bitwise XOR (`F_2`-linear). -/
theorem golay_parity_xor (a b : Nat) (ha : golayParityCheck a = true) (hb : golayParityCheck b = true) :
    golayParityCheck (a ^^^ b) = true := by
  unfold golayParityCheck at ha hb ⊢
  rw [List.all_eq_true] at ha hb ⊢
  intro r hr
  have ha' := ha r hr
  have hb' := hb r hr
  simp only [beq_iff_eq, popcount24_eq_popN] at ha' hb' ⊢
  rw [popN_xor_and_mod2]
  omega

private theorem golay_parity_zero : golayParityCheck 0 = true := by decide
private theorem golay_parity_allOnes : golayParityCheck 16777215 = true := by decide

private def golayB : List Nat := golayRows.map (fun r => r >>> 12)

private def xorMask (rows : List Nat) (m : Nat) : Nat :=
  let rec go (i : Nat) : List Nat → Nat → Nat
    | [], acc => acc
    | r :: rs, acc =>
      let acc' := if ((m >>> i) &&& 1) == 1 then acc ^^^ r else acc
      go (i + 1) rs acc'
  go 0 rows 0

private def golayColMask (j : Nat) : Nat :=
  (List.range 12).foldl (fun acc i =>
    if ((golayB.getD i 0 >>> j) &&& 1) == 1 then acc ||| (1 <<< i) else acc) 0

private theorem xorMask_golayB_ortho :
    (List.range 12).all (fun j => xorMask golayB (golayColMask j) == (1 <<< j)) = true := by
  decide

private theorem golayEncode_props (mask : Nat) :
    golayParityCheck (golayEncode mask) = true ∧
    golayEncode mask < 16777216 ∧
    (golayEncode mask &&& 4095) = (mask &&& 4095) := by
  have hrows : (golayRows.all fun r => golayParityCheck r && decide (r < 16777216)) = true := by decide
  have hlow : (List.range 12).all (fun i => (golayRows.getD i 0 &&& 4095) == (1 <<< i)) = true := by decide
  have hgo : ∀ (i : Nat) (rs : List Nat) (acc : Nat),
      (∀ r ∈ rs, golayParityCheck r = true ∧ r < 16777216) →
      (∀ k, k < rs.length → (rs.getD k 0 &&& 4095) = (1 <<< (i + k))) →
      golayParityCheck acc = true → acc < 16777216 →
      golayParityCheck (golayEncode.go mask i rs acc) = true ∧
      golayEncode.go mask i rs acc < 16777216 ∧
      (∀ b : Nat, b < 12 →
        (golayEncode.go mask i rs acc).testBit b =
          (acc.testBit b ^^ (decide (i ≤ b ∧ b < i + rs.length) && mask.testBit b))) := by
    intro i rs
    induction rs generalizing i with
    | nil =>
      intro acc _ _ hpa hlt
      refine ⟨hpa, hlt, fun b _ => ?_⟩
      by_cases h : i ≤ b
      · have hlt2 : ¬ (b < i) := by omega
        simp [golayEncode.go, h, hlt2]
      · simp [golayEncode.go, h]
    | cons r rs ih =>
      intro acc hr hrl hpa hlt
      have ⟨hpr, hltr⟩ := hr r (List.mem_cons_self ..)
      have hr0 : (r &&& 4095) = (1 <<< i) := by
        simpa using hrl 0 (by simp)
      have hcond_eq : (((mask >>> i) &&& 1) == 1) = mask.testBit i := by
        rw [and_one_eq_ite_testBit, Nat.testBit_shiftRight, Nat.add_zero]
        cases mask.testBit i <;> rfl
      let acc' := if ((mask >>> i) &&& 1) == 1 then acc ^^^ r else acc
      have hpa' : golayParityCheck acc' = true := by
        dsimp only [acc']; split
        · exact golay_parity_xor acc r hpa hpr
        · exact hpa
      have hlt' : acc' < 16777216 := by
        dsimp only [acc']; split
        · exact Nat.xor_lt_two_pow (n := 24) hlt hltr
        · exact hlt
      have hrec := ih (i + 1) acc'
        (fun x hx => hr x (List.mem_cons_of_mem r hx))
        (fun k hk => by
          have h := hrl (k + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
        hpa' hlt'
      refine ⟨hrec.1, hrec.2.1, fun b hb => ?_⟩
      simp only [golayEncode.go]
      rw [hrec.2.2 b hb]
      have hrb : r.testBit b = decide (b = i) := by
        have h4095 : (4095 : Nat).testBit b = true := by
          have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
                 b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have htb := congrArg (fun n => n.testBit b) hr0
        simp only [Nat.testBit_and, h4095, Bool.and_true, Nat.testBit_shiftLeft] at htb
        rw [htb]
        by_cases hbi : b = i
        · subst hbi; simp
        · by_cases hle : i ≤ b
          · have h1 : (1 : Nat).testBit (b - i) = false := by
              cases hm : b - i with
              | zero => omega
              | succ m => exact testBit_one_succ m
            simp [hbi, hle, h1]
          · simp [hbi, hle]
      dsimp only [acc']
      rw [hcond_eq]
      by_cases hbi : b = i
      · subst hbi
        have hlt1 : ¬ (b + 1 ≤ b) := by omega
        have hlt2 : b ≤ b ∧ b < b + (rs.length + 1) := by omega
        simp only [List.length_cons, hlt1, false_and, decide_false, Bool.false_and, Bool.xor_false,
                   hlt2]
        cases mask.testBit b <;> simp [Nat.testBit_xor, hrb]
      · have heq_range : decide (i + 1 ≤ b ∧ b < i + 1 + rs.length) = decide (i ≤ b ∧ b < i + (rs.length + 1)) := by
          by_cases h1 : i + 1 ≤ b ∧ b < i + 1 + rs.length
          · have h2 : i ≤ b ∧ b < i + (rs.length + 1) := by omega
            simp [h1, h2]
          · have h2 : ¬ (i ≤ b ∧ b < i + (rs.length + 1)) := by omega
            simp [h1, h2]
        simp only [List.length_cons, heq_range]
        cases mask.testBit i <;> simp [Nat.testBit_xor, hrb, hbi]
  have h1 := hgo 0 golayRows 0
    (fun r hr => by
      have h := List.all_eq_true.mp hrows r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h)
    (fun k hk => by
      have hk12 : k < 12 := by simpa [golay_generator_self_dual.1] using hk
      have h := List.all_eq_true.mp hlow k (List.mem_range.mpr hk12)
      simpa [beq_iff_eq] using h)
    golay_parity_zero (by decide)
  refine ⟨h1.1, h1.2.1, ?_⟩
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 12
  · have h4095 : (4095 : Nat).testBit b = true := by
      have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
             b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have htb := h1.2.2 b hb
    simp only [Nat.testBit_and, h4095, Bool.and_true]
    rw [golayEncode, htb]
    simp [golay_generator_self_dual.1, hb]
  · have h4095 : (4095 : Nat).testBit b = false := by
      apply Nat.testBit_lt_two_pow; have : 4095 < 2 ^ 12 := by decide
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_and, h4095]

private theorem popN12_shift12 (u r : Nat) :
    popN 24 ((u <<< 12) &&& r) = popN 12 (u &&& (r >>> 12)) := by
  have hgo : ∀ (k : Nat) (a : Nat), popN (12 + k) (a <<< 12) = popN k a := by
    intro k a
    have hstep : ∀ (m : Nat) (x : Nat), popN (m + k) (x <<< m) = popN k x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        have heq : m + 1 + k = (m + k) + 1 := by omega
        rw [heq, popN]
        have hb0 : (x <<< (m + 1)) &&& 1 = 0 := by
          rw [and_one_eq_ite_testBit]; simp
        have hsh : (x <<< (m + 1)) >>> 1 = x <<< m := by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
          by_cases h : m ≤ i
          · have h1 : m + 1 ≤ 1 + i := by omega
            have h2 : 1 + i - (m + 1) = i - m := by omega
            simp [h, h1, h2]
          · have h1 : ¬ (m + 1 ≤ 1 + i) := by omega
            simp [h, h1]
        rw [hb0, Nat.zero_add, hsh]
        exact ih x
    exact hstep 12 a
  have hand : (u <<< 12) &&& r = (u &&& (r >>> 12)) <<< 12 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h : 12 ≤ i
    · have h1 : 12 + (i - 12) = i := by omega
      simp [h, h1]
    · simp [h]
  rw [hand]
  exact hgo 12 (u &&& (r >>> 12))

/-- **Exact Parity-Check / Systematic-Encoder Equivalence for Extended Binary Golay `[24, 12, 8]`:**
    For every 24-bit word `c < 2^24`, `c` passes the 12 self-dual parity checks IF AND ONLY IF
    `c = golayEncode (c &&& 4095)`. Proved algebraically via `B^T B = I_12 (mod 2)`! -/
theorem golay_parity_equiv_encode (c : Nat) (hc : c < 16777216) :
    golayParityCheck c = true ↔ c = golayEncode (c &&& 4095) := by
  constructor
  · intro hpc
    have ⟨hpe, hlte, hlow⟩ := golayEncode_props (c &&& 4095)
    let d := c ^^^ golayEncode (c &&& 4095)
    have hpd : golayParityCheck d = true := golay_parity_xor c _ hpc hpe
    have hltd : d < 16777216 := Nat.xor_lt_two_pow (n := 24) hc hlte
    have hdlow : d &&& 4095 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have htb := congrArg (fun n => n.testBit i) hlow
      simp only [d, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at htb ⊢
      by_cases hi : (4095 : Nat).testBit i = true
      · simp [hi] at htb ⊢; exact htb.symm
      · simp [hi]
    let u := d >>> 12
    have hdu : d = u <<< 12 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [u, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases h : 12 ≤ i
      · have h1 : 12 + (i - 12) = i := by omega
        simp [h, h1]
      · have h4095 : (4095 : Nat).testBit i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                 i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have htb := congrArg (fun n => n.testBit i) hdlow
        simp [h, h4095, Nat.testBit_and] at htb ⊢; exact htb
    have hu_rows : ∀ b ∈ golayB, popN 12 (u &&& b) % 2 = 0 := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨r, hr, rfl⟩
      have hpr := List.all_eq_true.mp hpd r hr
      simp only [beq_iff_eq, popcount24_eq_popN, hdu, popN12_shift12] at hpr
      exact hpr
    have hu_xor : ∀ (m : Nat), popN 12 (u &&& xorMask golayB m) % 2 = 0 := by
      intro m
      have hgo : ∀ (i : Nat) (bs : List Nat) (acc : Nat),
          (∀ b ∈ bs, popN 12 (u &&& b) % 2 = 0) →
          popN 12 (u &&& acc) % 2 = 0 →
          popN 12 (u &&& xorMask.go m i bs acc) % 2 = 0 := by
        intro i bs
        induction bs generalizing i with
        | nil => intro acc _ hacc; exact hacc
        | cons b bs ih =>
          intro acc hbs hacc
          simp only [xorMask.go]
          apply ih (i + 1) _ (fun x hx => hbs x (List.mem_cons_of_mem b hx))
          split
          · rw [popN_and_xor_mod2]
            have hb := hbs b (List.mem_cons_self ..)
            omega
          · exact hacc
      exact hgo 0 golayB 0 hu_rows (by simp [popN_zero])
    have hu0 : u = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.zero_testBit]
      by_cases hj : j < 12
      · have horth := List.all_eq_true.mp xorMask_golayB_ortho j (List.mem_range.mpr hj)
        simp only [beq_iff_eq] at horth
        have hz := hu_xor (golayColMask j)
        rw [horth, popN_and_pow2 12 j hj u] at hz
        cases htb : u.testBit j
        · rfl
        · simp [htb] at hz
      · apply Nat.testBit_lt_two_pow
        have hult : u < 2 ^ 12 := by
          have : d < 4096 * 4096 := hltd
          change d >>> 12 < 2 ^ 12
          rw [Nat.shiftRight_eq_div_pow]; omega
        exact Nat.lt_of_lt_of_le hult (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hd0 : d = 0 := by rw [hdu, hu0]; rfl
    have heq : c = golayEncode (c &&& 4095) := by
      have hx : c ^^^ golayEncode (c &&& 4095) = 0 := hd0
      have h2 := congrArg (fun t => t ^^^ golayEncode (c &&& 4095)) hx
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h2
      exact h2
    exact heq
  · intro heq
    rw [heq]
    exact (golayEncode_props (c &&& 4095)).1

private theorem golayWeightSpectrumRec_other_zero (rs : List Nat) (code : Nat)
    (hother : (golayWeightSpectrumRec rs code).2.2.2.2.2 = 0) :
    ∀ (i : Nat) (mask : Nat),
      let w := popcount24 (golayEncode.go mask i rs code)
      w = 0 ∨ w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 24 := by
  induction rs generalizing code with
  | nil =>
    intro i mask
    dsimp only [golayEncode.go]
    unfold golayWeightSpectrumRec at hother
    split at hother
    · exact Or.inl ‹_›
    · exact Or.inr (Or.inl ‹_›)
    · exact Or.inr (Or.inr (Or.inl ‹_›))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ‹_›)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ‹_›)))
    · simp at hother
  | cons r rs ih =>
    intro i mask
    unfold golayWeightSpectrumRec at hother
    rcases hA : golayWeightSpectrumRec rs code with ⟨a0, a8, a12, a16, a24, aO⟩
    rcases hB : golayWeightSpectrumRec rs (code ^^^ r) with ⟨b0, b8, b12, b16, b24, bO⟩
    rw [hA, hB] at hother
    dsimp only at hother
    have h0 : (golayWeightSpectrumRec rs code).2.2.2.2.2 = 0 := by rw [hA]; dsimp only; omega
    have h1 : (golayWeightSpectrumRec rs (code ^^^ r)).2.2.2.2.2 = 0 := by rw [hB]; dsimp only; omega
    dsimp only [golayEncode.go]
    split
    · exact ih (code ^^^ r) h1 (i + 1) mask
    · exact ih code h0 (i + 1) mask

/-- **Allowed Weights of All Golay Codewords:**
    Every 24-bit word `c < 2^24` passing `golayParityCheck` has Hamming weight in `{0, 8, 12, 16, 24}`! -/
theorem golay_parity_weight_allowed (c : Nat) (hc : c < 16777216) (hg : golayParityCheck c = true) :
    popcount24 c = 0 ∨ popcount24 c = 8 ∨ popcount24 c = 12 ∨ popcount24 c = 16 ∨ popcount24 c = 24 := by
  have heq := (golay_parity_equiv_encode c hc).mp hg
  rw [heq]
  have hs := golay_exact_weight_enumerator.1
  unfold golayWeightSpectrum at hs
  have hother : (golayWeightSpectrumRec golayRows 0).2.2.2.2.2 = 0 := by rw [hs]
  exact golayWeightSpectrumRec_other_zero golayRows 0 hother 0 (c &&& 4095)

-- Structural lemmas for `fin24Fold` (generalized over prefix `k ≤ 24`)
private theorem fin24Fold_go_add_init (g : Fin 24 → Int) (k : Nat) (hk : k ≤ 24) (init : Int) :
    fin24Fold.go (fun acc i => acc + g i) k hk init =
      init + fin24Fold.go (fun acc i => acc + g i) k hk 0 := by
  induction k generalizing init with
  | zero => simp [fin24Fold.go]
  | succ n ih =>
    simp only [fin24Fold.go]
    rw [ih (by omega) (init + g ⟨n, by omega⟩), ih (by omega) (0 + g ⟨n, by omega⟩)]
    omega

private theorem fin24Fold_go_add_fn (g h : Fin 24 → Int) (k : Nat) (hk : k ≤ 24) :
    fin24Fold.go (fun acc i => acc + (g i + h i)) k hk 0 =
      fin24Fold.go (fun acc i => acc + g i) k hk 0 +
      fin24Fold.go (fun acc i => acc + h i) k hk 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [fin24Fold.go]
    rw [fin24Fold_go_add_init (fun i => g i + h i) n (by omega),
        fin24Fold_go_add_init g n (by omega),
        fin24Fold_go_add_init h n (by omega), ih (by omega)]
    omega

private theorem fin24Sum_add_fn (g h : Fin 24 → Int) :
    fin24Fold (fun acc i => acc + (g i + h i)) 0 =
      fin24Fold (fun acc i => acc + g i) 0 + fin24Fold (fun acc i => acc + h i) 0 :=
  fin24Fold_go_add_fn g h 24 (Nat.le_refl 24)

private theorem fin24Fold_go_scale (c : Int) (g : Fin 24 → Int) (k : Nat) (hk : k ≤ 24) :
    fin24Fold.go (fun acc i => acc + c * g i) k hk 0 =
      c * fin24Fold.go (fun acc i => acc + g i) k hk 0 := by
  induction k with
  | zero => simp [fin24Fold.go]
  | succ n ih =>
    simp only [fin24Fold.go]
    rw [fin24Fold_go_add_init (fun i => c * g i) n (by omega),
        fin24Fold_go_add_init g n (by omega), ih (by omega)]
    grind

private theorem fin24Sum_scale (c : Int) (g : Fin 24 → Int) :
    fin24Fold (fun acc i => acc + c * g i) 0 = c * fin24Fold (fun acc i => acc + g i) 0 :=
  fin24Fold_go_scale c g 24 (Nat.le_refl 24)

private theorem fin24Fold_go_const (c : Int) (k : Nat) (hk : k ≤ 24) :
    fin24Fold.go (fun acc _ => acc + c) k hk 0 = Int.ofNat k * c := by
  induction k with
  | zero => simp [fin24Fold.go]
  | succ n ih =>
    simp only [fin24Fold.go]
    rw [fin24Fold_go_add_init (fun _ => c) n (by omega), ih (by omega)]
    grind

private theorem fin24Sum_const (c : Int) :
    fin24Fold (fun acc _ => acc + c) 0 = 24 * c :=
  fin24Fold_go_const c 24 (Nat.le_refl 24)

private theorem fin24Fold_go_congr (g h : Fin 24 → Int) (k : Nat) (hk : k ≤ 24)
    (heq : ∀ i : Fin 24, i.val < k → g i = h i) :
    fin24Fold.go (fun acc i => acc + g i) k hk 0 = fin24Fold.go (fun acc i => acc + h i) k hk 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [fin24Fold.go]
    rw [fin24Fold_go_add_init g n (by omega), fin24Fold_go_add_init h n (by omega),
        heq ⟨n, by omega⟩ (by simp), ih (by omega) (fun i hi => heq i (by omega))]

private theorem fin24Sum_congr (g h : Fin 24 → Int) (heq : ∀ i, g i = h i) :
    fin24Fold (fun acc i => acc + g i) 0 = fin24Fold (fun acc i => acc + h i) 0 :=
  fin24Fold_go_congr g h 24 (Nat.le_refl 24) (fun i _ => heq i)

private theorem fin24Fold_go_congr_mod (M : Int) (g h : Fin 24 → Int) (k : Nat) (hk : k ≤ 24)
    (hM : ∀ i : Fin 24, i.val < k → g i % M = h i % M) :
    fin24Fold.go (fun acc i => acc + g i) k hk 0 % M =
      fin24Fold.go (fun acc i => acc + h i) k hk 0 % M := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [fin24Fold.go]
    rw [fin24Fold_go_add_init g n (by omega), fin24Fold_go_add_init h n (by omega)]
    have h1 := hM ⟨n, by omega⟩ (by simp)
    have h2 := ih (by omega) (fun i hi => hM i (by omega))
    rw [Int.add_emod, Int.add_emod (0 + h ⟨n, by omega⟩), Int.zero_add, Int.zero_add, h1, h2]

private theorem fin24Sum_congr_mod (M : Int) (g h : Fin 24 → Int) (hM : ∀ i, g i % M = h i % M) :
    fin24Fold (fun acc i => acc + g i) 0 % M = fin24Fold (fun acc i => acc + h i) 0 % M :=
  fin24Fold_go_congr_mod M g h 24 (Nat.le_refl 24) (fun i _ => hM i)

private theorem fin24Fold_go_le (g h : Fin 24 → Int) (k : Nat) (hk : k ≤ 24)
    (hle : ∀ i : Fin 24, i.val < k → g i ≤ h i) :
    fin24Fold.go (fun acc i => acc + g i) k hk 0 ≤ fin24Fold.go (fun acc i => acc + h i) k hk 0 := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [fin24Fold.go]
    rw [fin24Fold_go_add_init g n (by omega), fin24Fold_go_add_init h n (by omega)]
    have h1 := hle ⟨n, by omega⟩ (by simp)
    have h2 := ih (by omega) (fun i hi => hle i (by omega))
    omega

private theorem fin24Sum_le (g h : Fin 24 → Int) (hle : ∀ i, g i ≤ h i) :
    fin24Fold (fun acc i => acc + g i) 0 ≤ fin24Fold (fun acc i => acc + h i) 0 :=
  fin24Fold_go_le g h 24 (Nat.le_refl 24) (fun i _ => hle i)

private theorem fin24Fold_go_ge_single (g : Fin 24 → Int) (k : Nat) (hk : k ≤ 24)
    (hnn : ∀ i : Fin 24, i.val < k → 0 ≤ g i) (j : Fin 24) (hj : j.val < k) :
    g j ≤ fin24Fold.go (fun acc i => acc + g i) k hk 0 := by
  induction k with
  | zero => omega
  | succ n ih =>
    simp only [fin24Fold.go]
    rw [fin24Fold_go_add_init g n (by omega)]
    have hrest_nn : 0 ≤ fin24Fold.go (fun acc i => acc + g i) n (by omega) 0 := by
      have := fin24Fold_go_le (fun _ => 0) g n (by omega) (fun i hi => hnn i (by omega))
      rw [fin24Fold_go_const] at this; omega
    by_cases hjn : j.val = n
    · have hjeq : j = ⟨n, by omega⟩ := Fin.ext hjn
      rw [hjeq]; omega
    · have hsub := ih (by omega) (fun i hi => hnn i (by omega)) (by omega)
      have hn_nn := hnn ⟨n, by omega⟩ (by simp)
      omega

private theorem fin24Sum_ge_single (g : Fin 24 → Int) (hnn : ∀ i, 0 ≤ g i) (j : Fin 24) :
    g j ≤ fin24Fold (fun acc i => acc + g i) 0 :=
  fin24Fold_go_ge_single g 24 (Nat.le_refl 24) (fun i _ => hnn i) j j.isLt

private theorem fin24Sum_eq_zero_imp (g : Fin 24 → Int) (hnn : ∀ i, 0 ≤ g i)
    (hz : fin24Fold (fun acc i => acc + g i) 0 = 0) : ∀ i, g i = 0 := by
  intro i
  have h1 := hnn i
  have h2 := fin24Sum_ge_single g hnn i
  omega

private theorem fin24Count_eq_sum (p : Fin 24 → Bool) :
    Int.ofNat (fin24Fold (fun acc i => if p i then acc + 1 else acc) 0) =
      fin24Fold (fun acc i => acc + if p i then 1 else 0) 0 := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 24) (acc : Nat),
      Int.ofNat (fin24Fold.go (fun a i => if p i then a + 1 else a) k hk acc) =
        fin24Fold.go (fun a i => a + if p i then 1 else 0) k hk (Int.ofNat acc) := by
    intro k
    induction k with
    | zero => intro _ acc; rfl
    | succ n ih =>
      intro hk acc
      simp only [fin24Fold.go]
      cases hp : p ⟨n, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        exact ih (by omega) acc
      · simp only [↓reduceIte]
        have h := ih (by omega) (acc + 1)
        simpa [Int.natCast_add] using h
  exact hgo 24 (Nat.le_refl 24) 0

private theorem vec24Bits_go_spec (m : Int) (x : Vec24) (k : Nat) (hk : k ≤ 24) (acc : Nat)
    (hacc_lt : acc < 16777216) (hacc_low : ∀ j : Nat, j < k → acc.testBit j = false) :
    let res := fin24Fold.go
      (fun a i => if ((x i - m) / 2) % 2 == 1 then a ||| (1 <<< i.val) else a) k hk acc
    res < 16777216 ∧
    (∀ j : Nat, res.testBit j =
      if hjk : j < k then (((x ⟨j, by omega⟩ - m) / 2) % 2 == 1) else acc.testBit j) := by
  induction k generalizing acc with
  | zero =>
    dsimp only [fin24Fold.go]
    refine ⟨hacc_lt, fun j => by simp⟩
  | succ n ih =>
    dsimp only [fin24Fold.go]
    let bitn := (((x ⟨n, by omega⟩ - m) / 2) % 2 == 1)
    let acc' := if bitn then acc ||| (1 <<< n) else acc
    have hpow_lt : (1 <<< n) < 16777216 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : n < 24)) (by decide)
    have hacc'_lt : acc' < 16777216 := by
      dsimp only [acc']; split
      · exact Nat.or_lt_two_pow (n := 24) hacc_lt hpow_lt
      · exact hacc_lt
    have hacc'_low : ∀ j, j < n → acc'.testBit j = false := by
      intro j hj
      dsimp only [acc']; split
      · simp only [Nat.testBit_or, hacc_low j (by omega), Bool.false_or, Nat.testBit_shiftLeft]
        have hlt : ¬ (n ≤ j) := by omega
        simp [hlt]
      · exact hacc_low j (by omega)
    have hrec := ih (by omega) acc' hacc'_lt hacc'_low
    refine ⟨hrec.1, fun j => ?_⟩
    rw [hrec.2 j]
    by_cases hjn : j < n
    · have hjn1 : j < n + 1 := by omega
      simp [hjn, hjn1]
    · by_cases hjeq : j = n
      · subst hjeq
        have h1 : ¬ (j < j) := by omega
        have h2 : j < j + 1 := by omega
        simp only [h1, ↓reduceDIte, h2, acc']
        cases hb : bitn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [bitn] at hb
          rw [hacc_low j (by omega), hb]
        · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, hacc_low j (by omega), Bool.false_or]
          dsimp only [bitn] at hb
          rw [hb]; simp
      · have h1 : ¬ (j < n) := hjn
        have h2 : ¬ (j < n + 1) := by omega
        simp only [h1, h2, ↓reduceDIte, acc']
        split
        · simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          have hle : n ≤ j := by omega
          have hne : j - n ≠ 0 := by omega
          simp [hle, Nat.testBit_one_eq_true_iff_self_eq_zero, hne]
        · rfl

private theorem vec24Bits_lt (m : Int) (x : Vec24) : vec24Bits m x < 16777216 :=
  (vec24Bits_go_spec m x 24 (Nat.le_refl 24) 0 (by decide) (fun _ _ => by simp)).1

private theorem vec24Bits_testBit (m : Int) (x : Vec24) (j : Nat) :
    (vec24Bits m x).testBit j =
      if hj : j < 24 then (((x ⟨j, hj⟩ - m) / 2) % 2 == 1) else false := by
  have h := (vec24Bits_go_spec m x 24 (Nat.le_refl 24) 0 (by decide) (fun _ _ => by simp)).2 j
  rw [Nat.zero_testBit] at h
  exact h

private theorem popN_eq_fin24Sum (c : Nat) :
    Int.ofNat (popcount24 c) = fin24Fold (fun acc i => acc + if c.testBit i.val then 1 else 0) 0 := by
  rw [popcount24_eq_popN]
  have hgo : ∀ (k : Nat) (hk : k ≤ 24),
      Int.ofNat (popN k c) = fin24Fold.go (fun acc i => acc + if c.testBit i.val then 1 else 0) k hk 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ n ih =>
      intro hk
      have hpop : popN (n + 1) c = popN n c + (if c.testBit n then 1 else 0) := by
        have hsplit : ∀ (m : Nat) (v : Nat), popN (m + 1) v = popN m v + (if v.testBit m then 1 else 0) := by
          intro m
          induction m with
          | zero =>
            intro v
            simp only [popN, Nat.add_zero, Nat.zero_add]
            exact and_one_eq_ite_testBit v
          | succ m ihm =>
            intro v
            change (v &&& 1) + popN (m + 1) (v >>> 1) = (v &&& 1) + popN m (v >>> 1) + (if v.testBit (m + 1) then 1 else 0)
            rw [ihm (v >>> 1)]
            have htb : (v >>> 1).testBit m = v.testBit (m + 1) := by
              rw [Nat.testBit_shiftRight]; congr 1; omega
            rw [htb]; omega
        exact hsplit n c
      simp only [fin24Fold.go]
      rw [fin24Fold_go_add_init (fun i => if c.testBit i.val then 1 else 0) n (by omega),
          ← ih (by omega), hpop]
      have hcast : ∀ a b : Nat, Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := fun _ _ => rfl
      rw [hcast]
      cases c.testBit n <;> simp <;> omega
  exact hgo 24 (Nat.le_refl 24)

private theorem popcount24_vec24Bits_eq_sum (m : Int) (x : Vec24) :
    Int.ofNat (popcount24 (vec24Bits m x)) =
      fin24Fold (fun acc i => acc + if ((x i - m) / 2) % 2 == 1 then 1 else 0) 0 := by
  rw [popN_eq_fin24Sum]
  apply fin24Sum_congr; intro i
  simp only [vec24Bits_testBit, i.isLt, ↓reduceDIte]

private theorem ediv2_mod2_eq1_iff (a m : Int) (hm : m = 0 ∨ m = 1) (hp : a % 2 = m) :
    (((a - m) / 2) % 2 == 1) = ((a - m) % 4 == 2) := by
  have h1 : ((a - m) / 2) % 2 = 1 ↔ (a - m) % 4 = 2 := by
    rcases hm with rfl | rfl <;> omega
  by_cases h : (a - m) % 4 = 2
  · have h2 := h1.mpr h
    have ht1 : (((a - m) / 2) % 2 == 1) = true := beq_iff_eq.mpr h2
    have ht2 : ((a - m) % 4 == 2) = true := beq_iff_eq.mpr h
    rw [ht1, ht2]
  · have h2 : ((a - m) / 2) % 2 ≠ 1 := fun hc => h (h1.mp hc)
    have hf1 : (((a - m) / 2) % 2 == 1) = false := beq_eq_false_iff_ne.mpr h2
    have hf2 : ((a - m) % 4 == 2) = false := beq_eq_false_iff_ne.mpr h
    rw [hf1, hf2]

/-- **Additive Closure of the 24D Conway Leech Lattice `sqrt(8) * Lambda_24`:**
    For any `x, y ∈ sqrt(8) * Lambda_24`, their sum `x + y` lies in `sqrt(8) * Lambda_24`. -/
theorem leech24_closed_add (x y : Vec24) (hx : IsInLeech24 x) (hy : IsInLeech24 y) :
    IsInLeech24 (vec24Add x y) := by
  rcases hx with ⟨mx, hmx, hxpar, hxsum, hxgol⟩
  rcases hy with ⟨my, hmy, hypar, hysum, hygol⟩
  let mxy : Int := if mx = my then 0 else 1
  have hmxy : mxy = 0 ∨ mxy = 1 := by dsimp only [mxy]; split <;> simp
  have hxypar : ∀ i : Fin 24, vec24Add x y i % 2 = mxy := by
    intro i; have hxi := hxpar i; have hyi := hypar i
    simp only [vec24Add, mxy]
    rcases hmx with rfl | rfl <;> rcases hmy with rfl | rfl <;> simp <;> omega
  refine ⟨mxy, hmxy, hxypar, ?_, ?_⟩
  · have hsum : vec24Sum (vec24Add x y) = vec24Sum x + vec24Sum y := fin24Sum_add_fn x y
    rw [hsum]; dsimp only [mxy]
    rcases hmx with rfl | rfl <;> rcases hmy with rfl | rfl <;> simp at hxsum hysum ⊢ <;> omega
  · have hbits : vec24Bits mxy (vec24Add x y) =
        vec24Bits mx x ^^^ vec24Bits my y ^^^ (if mx = 1 ∧ my = 1 then 16777215 else 0) := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [vec24Bits_testBit, Nat.testBit_xor, Nat.testBit_xor, vec24Bits_testBit, vec24Bits_testBit]
      by_cases hj : j < 24
      · simp only [hj, ↓reduceDIte]
        have hxi := hxpar ⟨j, hj⟩
        have hyi := hypar ⟨j, hj⟩
        have hxyi := hxypar ⟨j, hj⟩
        rw [ediv2_mod2_eq1_iff (vec24Add x y ⟨j, hj⟩) mxy hmxy hxyi,
            ediv2_mod2_eq1_iff (x ⟨j, hj⟩) mx hmx hxi,
            ediv2_mod2_eq1_iff (y ⟨j, hj⟩) my hmy hyi]
        have hall : (16777215 : Nat).testBit j = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                 j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
                 j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
                           rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp only [vec24Add, mxy]
        rcases hmx with rfl | rfl <;> rcases hmy with rfl | rfl
        · simp only [Int.reduceEq, ↓reduceIte, Int.sub_zero, and_self, Nat.zero_testBit, Bool.xor_false]
          cases h1 : (x ⟨j, hj⟩ % 4 == 2) <;> cases h2 : (y ⟨j, hj⟩ % 4 == 2) <;>
            (simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, beq_iff_eq, beq_eq_false_iff_ne] at h1 h2 ⊢; omega)
        · simp only [Int.reduceEq, false_and, ↓reduceIte, Int.sub_zero, Nat.zero_testBit, Bool.xor_false]
          cases h1 : (x ⟨j, hj⟩ % 4 == 2) <;> cases h2 : ((y ⟨j, hj⟩ - 1) % 4 == 2) <;>
            (simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, beq_iff_eq, beq_eq_false_iff_ne] at h1 h2 ⊢; omega)
        · simp only [Int.reduceEq, and_false, ↓reduceIte, Int.sub_zero, Nat.zero_testBit, Bool.xor_false]
          cases h1 : ((x ⟨j, hj⟩ - 1) % 4 == 2) <;> cases h2 : (y ⟨j, hj⟩ % 4 == 2) <;>
            (simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, beq_iff_eq, beq_eq_false_iff_ne] at h1 h2 ⊢; omega)
        · simp only [↓reduceIte, Int.sub_zero, and_self, hall]
          cases h1 : ((x ⟨j, hj⟩ - 1) % 4 == 2) <;> cases h2 : ((y ⟨j, hj⟩ - 1) % 4 == 2) <;>
            (simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, beq_iff_eq, beq_eq_false_iff_ne] at h1 h2 ⊢; omega)
      · simp only [hj, ↓reduceDIte, Bool.xor_false]
        split
        · have hall : (16777215 : Nat).testBit j = false := by
            apply Nat.testBit_lt_two_pow
            exact Nat.lt_of_lt_of_le (by decide : 16777215 < 2 ^ 24) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          simp [hall]
        · simp
    rw [hbits]
    have hxy := golay_parity_xor _ _ hxgol hygol
    split
    · exact golay_parity_xor _ _ hxy golay_parity_allOnes
    · exact golay_parity_xor _ _ hxy golay_parity_zero

/-- **Negation Closure of the 24D Conway Leech Lattice `sqrt(8) * Lambda_24`.** -/
theorem leech24_closed_neg (x : Vec24) (hx : IsInLeech24 x) :
    IsInLeech24 (vec24Neg x) := by
  rcases hx with ⟨mx, hmx, hxpar, hxsum, hxgol⟩
  have hnegpar : ∀ i : Fin 24, vec24Neg x i % 2 = mx := by
    intro i; have hxi := hxpar i; simp only [vec24Neg]
    rcases hmx with rfl | rfl <;> omega
  refine ⟨mx, hmx, hnegpar, ?_, ?_⟩
  · have hsum : vec24Sum (vec24Neg x) = -vec24Sum x := by
      have h := fin24Sum_scale (-1) x
      have hc : fin24Fold (fun acc i => acc + (-1) * x i) 0 = vec24Sum (vec24Neg x) := by
        apply fin24Sum_congr; intro i; simp [vec24Neg]
      rw [← hc, h]; change -1 * vec24Sum x = -vec24Sum x; omega
    rw [hsum]; rcases hmx with rfl | rfl <;> simp at hxsum ⊢ <;> omega
  · have hbits : vec24Bits mx (vec24Neg x) =
        vec24Bits mx x ^^^ (if mx = 1 then 16777215 else 0) := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [vec24Bits_testBit, Nat.testBit_xor, vec24Bits_testBit]
      by_cases hj : j < 24
      · simp only [hj, ↓reduceDIte]
        have hxi := hxpar ⟨j, hj⟩
        have hni := hnegpar ⟨j, hj⟩
        rw [ediv2_mod2_eq1_iff (vec24Neg x ⟨j, hj⟩) mx hmx hni,
            ediv2_mod2_eq1_iff (x ⟨j, hj⟩) mx hmx hxi]
        simp only [vec24Neg]
        have hall : (16777215 : Nat).testBit j = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                 j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
                 j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
                           rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rcases hmx with rfl | rfl
        · simp only [Int.reduceEq, ↓reduceIte, Int.sub_zero, Nat.zero_testBit, Bool.xor_false]
          cases h1 : (x ⟨j, hj⟩ % 4 == 2) <;>
            (simp only [beq_iff_eq, beq_eq_false_iff_ne] at h1 ⊢; omega)
        · simp only [↓reduceIte, hall]
          cases h1 : ((x ⟨j, hj⟩ - 1) % 4 == 2) <;>
            (simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, beq_iff_eq, beq_eq_false_iff_ne] at h1 ⊢; omega)
      · simp only [hj, ↓reduceDIte]
        split
        · have hall : (16777215 : Nat).testBit j = false := by
            apply Nat.testBit_lt_two_pow
            exact Nat.lt_of_lt_of_le (by decide : 16777215 < 2 ^ 24) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          simp [hall]
        · simp
    rw [hbits]
    split
    · exact golay_parity_xor _ _ hxgol golay_parity_allOnes
    · exact golay_parity_xor _ _ hxgol golay_parity_zero

/-- **Evenness of the 24D Conway Leech Lattice:**
    Every vector `x ∈ sqrt(8) * Lambda_24` has squared norm divisible by `16` (`‖v‖² ∈ 2Z` in `Lambda_24`). -/
theorem leech24_even_norm_mod16 (x : Vec24) (hx : IsInLeech24 x) :
    vec24NormSq x % 16 = 0 := by
  rcases hx with ⟨m, hm, hpar, hsum, hgol⟩
  have hw := golay_parity_weight_allowed (vec24Bits m x) (vec24Bits_lt m x) hgol
  have hw4 : Int.ofNat (popcount24 (vec24Bits m x)) % 4 = 0 := by
    rcases hw with h | h | h | h | h <;> (rw [h]; decide)
  rcases hm with rfl | rfl
  · -- m = 0: x_i^2 ≡ 4 * bit_0(x_i) (mod 16)
    have hpt : ∀ i : Fin 24, (x i * x i) % 16 = (4 * (if ((x i - 0) / 2) % 2 == 1 then (1 : Int) else 0)) % 16 := by
      intro i
      have hi := hpar i
      have hm4 : x i % 4 = 0 ∨ x i % 4 = 2 := by omega
      have hsq_mod : (x i * x i) % 16 = ((x i % 16) * (x i % 16)) % 16 := Int.mul_emod _ _ _
      have hcases : x i % 16 = 0 ∨ x i % 16 = 2 ∨ x i % 16 = 4 ∨ x i % 16 = 6 ∨
                    x i % 16 = 8 ∨ x i % 16 = 10 ∨ x i % 16 = 12 ∨ x i % 16 = 14 := by omega
      rcases hcases with h | h | h | h | h | h | h | h <;>
        (rw [hsq_mod, h]; cases hb : (((x i - 0) / 2) % 2 == 1) <;> simp_all [beq_iff_eq] <;> omega)
    have hmod := fin24Sum_congr_mod 16 (fun i => x i * x i)
      (fun i => 4 * (if ((x i - 0) / 2) % 2 == 1 then (1 : Int) else 0)) hpt
    change vec24NormSq x % 16 = _ at hmod
    rw [fin24Sum_scale, ← popcount24_vec24Bits_eq_sum 0 x] at hmod
    omega
  · -- m = 1: x_i^2 ≡ 2 * x_i - 1 + 4 * bit_1(x_i) (mod 16)
    have hpt : ∀ i : Fin 24,
        (x i * x i) % 16 = (2 * x i + (-1) + 4 * (if ((x i - 1) / 2) % 2 == 1 then (1 : Int) else 0)) % 16 := by
      intro i
      have hi := hpar i
      have hsq_mod : (x i * x i) % 16 = ((x i % 16) * (x i % 16)) % 16 := Int.mul_emod _ _ _
      have hcases : x i % 16 = 1 ∨ x i % 16 = 3 ∨ x i % 16 = 5 ∨ x i % 16 = 7 ∨
                    x i % 16 = 9 ∨ x i % 16 = 11 ∨ x i % 16 = 13 ∨ x i % 16 = 15 := by omega
      rcases hcases with h | h | h | h | h | h | h | h <;>
        (rw [hsq_mod, h]; cases hb : (((x i - 1) / 2) % 2 == 1) <;> simp_all [beq_iff_eq] <;> omega)
    have hmod := fin24Sum_congr_mod 16 (fun i => x i * x i)
      (fun i => (2 * x i + (-1)) + 4 * (if ((x i - 1) / 2) % 2 == 1 then (1 : Int) else 0)) hpt
    change vec24NormSq x % 16 = _ at hmod
    rw [fin24Sum_add_fn, fin24Sum_add_fn, fin24Sum_scale, fin24Sum_const, fin24Sum_scale,
        ← popcount24_vec24Bits_eq_sum 1 x] at hmod
    change vec24NormSq x % 16 = (2 * vec24Sum x + 24 * -1 + 4 * Int.ofNat (popcount24 (vec24Bits 1 x))) % 16 at hmod
    omega

private theorem int_sq_ge_of_ne_zero (a : Int) (ha : a ≠ 0) : 1 ≤ a * a := by
  by_cases h : 0 < a
  · have : 1 ≤ a := by omega
    have := Int.mul_le_mul this this (by omega) (by omega); omega
  · have : 1 ≤ -a := by omega
    have h1 := Int.mul_le_mul this this (by omega) (by omega)
    have h2 : (-a) * (-a) = a * a := by grind
    omega

private theorem int_sq_ge_4_of_mod4_eq2 (a : Int) (h : a % 4 = 2) : 4 ≤ a * a := by
  by_cases hpos : 0 ≤ a
  · have : 2 ≤ a := by omega
    have := Int.mul_le_mul this this (by omega) (by omega); omega
  · have : 2 ≤ -a := by omega
    have h1 := Int.mul_le_mul this this (by omega) (by omega)
    have h2 : (-a) * (-a) = a * a := by grind
    omega

private theorem int_sq_ge_16_of_mod4_zero_ne (a : Int) (hm : a % 4 = 0) (hne : a ≠ 0) : 16 ≤ a * a := by
  by_cases hpos : 0 ≤ a
  · have : 4 ≤ a := by omega
    have := Int.mul_le_mul this this (by omega) (by omega); omega
  · have : 4 ≤ -a := by omega
    have h1 := Int.mul_le_mul this this (by omega) (by omega)
    have h2 : (-a) * (-a) = a * a := by grind
    omega

private theorem int_sq_ge_25_of_abs_ge5 (a : Int) (h : 5 ≤ a ∨ a ≤ -5) : 25 ≤ a * a := by
  rcases h with h1 | h2
  · have := Int.mul_le_mul h1 h1 (by omega) (by omega); omega
  · have h3 : 5 ≤ -a := by omega
    have h4 := Int.mul_le_mul h3 h3 (by omega) (by omega)
    have h5 : (-a) * (-a) = a * a := by grind
    omega

private theorem int_sq_ge_64_of_abs_ge8 (a : Int) (h : 8 ≤ a ∨ a ≤ -8) : 64 ≤ a * a := by
  rcases h with h1 | h2
  · have := Int.mul_le_mul h1 h1 (by omega) (by omega); omega
  · have h3 : 8 ≤ -a := by omega
    have h4 := Int.mul_le_mul h3 h3 (by omega) (by omega)
    have h5 : (-a) * (-a) = a * a := by grind
    omega

/-- **Rootlessness of the 24D Conway Leech Lattice (`min ‖v‖² = 4` in `Lambda_24`):**
    Every nonzero vector `x ∈ sqrt(8) * Lambda_24` satisfies `vec24NormSq x ≥ 32`!
    There are ZERO vectors of squared norm `16` (i.e. ZERO roots of norm² `2` in `Lambda_24`). -/
theorem leech24_no_roots (x : Vec24) (hx : IsInLeech24 x) (hnz : ∃ j : Fin 24, x j ≠ 0) :
    32 ≤ vec24NormSq x := by
  have heven := leech24_even_norm_mod16 x hx
  rcases hnz with ⟨j, hj⟩
  have hge1 : 1 ≤ vec24NormSq x := by
    have := fin24Sum_ge_single (fun i => x i * x i) (fun i => int_sq_nonneg (x i)) j
    have hsq := int_sq_ge_of_ne_zero (x j) hj
    change x j * x j ≤ vec24NormSq x at this
    omega
  by_cases h16 : vec24NormSq x = 16
  · exfalso
    rcases hx with ⟨m, hm, hpar, hsum, hgol⟩
    rcases hm with rfl | rfl
    · -- m = 0: check Golay codeword weight w = popcount24 (vec24Bits 0 x)
      have hw := golay_parity_weight_allowed (vec24Bits 0 x) (vec24Bits_lt 0 x) hgol
      rcases hw with hw0 | hw8 | hw12 | hw16 | hw24
      · -- w = 0: every coordinate is divisible by 4, and x j ≠ 0 gives x j^2 ≥ 16
        have hdiv4 : ∀ i : Fin 24, x i % 4 = 0 := by
          intro i
          have hsum0 := popcount24_vec24Bits_eq_sum 0 x
          rw [hw0] at hsum0
          have hzi := fin24Sum_eq_zero_imp (fun k => if ((x k - 0) / 2) % 2 == 1 then (1 : Int) else 0)
            (fun k => by split <;> omega) hsum0.symm i
          have hpi := hpar i
          cases hb : (((x i - 0) / 2) % 2 == 1)
          · simp only [beq_eq_false_iff_ne] at hb; omega
          · rw [hb] at hzi; simp at hzi
        have hxj16 : 16 ≤ x j * x j := int_sq_ge_16_of_mod4_zero_ne (x j) (hdiv4 j) hj
        -- All other coordinates must be 0, and x j = ±4!
        have hrest0 : ∀ i : Fin 24, i ≠ j → x i = 0 := by
          intro i hij
          by_cases hne : x i = 0
          · exact hne
          · exfalso
            have hxi16 := int_sq_ge_16_of_mod4_zero_ne (x i) (hdiv4 i) hne
            have hle := fin24Sum_le (fun k => if k = i ∨ k = j then (16 : Int) else 0) (fun k => x k * x k)
              (fun k => by
                by_cases hk1 : k = i
                · subst hk1; simp [hxi16]
                · by_cases hk2 : k = j
                  · subst hk2; simp [hxj16]
                  · simp [hk1, hk2, int_sq_nonneg])
            have hsum32 : fin24Fold (fun acc k => acc + if k = i ∨ k = j then (16 : Int) else 0) 0 = 32 := by
              have hdecomp : ∀ k : Fin 24,
                  (if k = i ∨ k = j then (16 : Int) else 0) =
                  (if k = i then 16 else 0) + (if k = j then 16 else 0) := by
                intro k
                by_cases hki : k = i
                · subst hki; simp [hij]
                · by_cases hkj : k = j <;> simp [hki, hkj, Ne.symm hij]
              rw [fin24Sum_congr _ _ hdecomp, fin24Sum_add_fn]
              have hsingle : ∀ (t : Fin 24), fin24Fold (fun acc k => acc + if k = t then (16 : Int) else 0) 0 = 16 := by
                intro t
                have hgo : ∀ (k : Nat) (hk : k ≤ 24),
                    fin24Fold.go (fun acc r => acc + if r = t then (16 : Int) else 0) k hk 0 =
                      if t.val < k then 16 else 0 := by
                  intro k; induction k with
                  | zero => intro _; simp [fin24Fold.go]
                  | succ n ih =>
                    intro hk; simp only [fin24Fold.go]
                    rw [fin24Fold_go_add_init (fun r => if r = t then (16 : Int) else 0) n (by omega), ih (by omega)]
                    by_cases htn : t.val = n
                    · have hteq : (⟨n, by omega⟩ : Fin 24) = t := Fin.ext htn.symm
                      have hlt1 : ¬ (t.val < n) := by omega
                      have hlt2 : t.val < n + 1 := by omega
                      simp [hteq, hlt1, hlt2]
                    · have hne' : (⟨n, by omega⟩ : Fin 24) ≠ t := fun he => htn (congrArg Fin.val he).symm
                      by_cases hlt : t.val < n
                      · have hlt2 : t.val < n + 1 := by omega
                        simp [hne', hlt, hlt2]
                      · have hlt2 : ¬ (t.val < n + 1) := by omega
                        simp [hne', hlt, hlt2]
                unfold fin24Fold; simpa [t.isLt] using hgo 24 (Nat.le_refl 24)
              rw [hsingle i, hsingle j]; rfl
            change _ ≤ vec24NormSq x at hle
            omega
        have hxj_eq : x j = 4 ∨ x j = -4 := by
          have hle := fin24Sum_ge_single (fun k => x k * x k) (fun k => int_sq_nonneg (x k)) j
          change x j * x j ≤ vec24NormSq x at hle
          have hdiv := hdiv4 j
          by_cases hok : x j = 4 ∨ x j = -4
          · exact hok
          · exfalso
            have hge8 : 8 ≤ x j ∨ x j ≤ -8 := by omega
            have := int_sq_ge_64_of_abs_ge8 (x j) hge8; omega
        have hsum_j : vec24Sum x = x j := by
          have hcongr : ∀ k : Fin 24, x k = if k = j then x j else 0 := by
            intro k; by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj, hrest0 k hkj]
          change fin24Fold (fun acc k => acc + x k) 0 = x j
          rw [fin24Sum_congr x _ hcongr]
          have hgo : ∀ (k : Nat) (hk : k ≤ 24),
              fin24Fold.go (fun acc r => acc + if r = j then x j else 0) k hk 0 =
                if j.val < k then x j else 0 := by
            intro k; induction k with
            | zero => intro _; simp [fin24Fold.go]
            | succ n ih =>
              intro hk; simp only [fin24Fold.go]
              rw [fin24Fold_go_add_init (fun r => if r = j then x j else 0) n (by omega), ih (by omega)]
              by_cases hjn : j.val = n
              · have hjeq : (⟨n, by omega⟩ : Fin 24) = j := Fin.ext hjn.symm
                have h1 : ¬ (j.val < n) := by omega
                have h2 : j.val < n + 1 := by omega
                simp [hjeq, h1, h2]
              · have hne : (⟨n, by omega⟩ : Fin 24) ≠ j := fun he => hjn (congrArg Fin.val he).symm
                by_cases hlt : j.val < n
                · have h2 : j.val < n + 1 := by omega
                  simp [hne, hlt, h2]
                · have h2 : ¬ (j.val < n + 1) := by omega
                  simp [hne, hlt, h2]
          unfold fin24Fold; simpa [j.isLt] using hgo 24 (Nat.le_refl 24)
        rw [hsum_j] at hsum
        rcases hxj_eq with h4 | hm4
        · rw [h4] at hsum; omega
        · rw [hm4] at hsum; omega
      all_goals
        have hle := fin24Sum_le
          (fun i => 4 * (if ((x i - 0) / 2) % 2 == 1 then (1 : Int) else 0))
          (fun i => x i * x i)
          (fun i => by
            cases hb : (((x i - 0) / 2) % 2 == 1)
            · simp [int_sq_nonneg]
            · simp only [↓reduceIte, Int.mul_one]
              have hi := hpar i
              have hmod2 : x i % 4 = 2 := by simp [beq_iff_eq] at hb; omega
              exact int_sq_ge_4_of_mod4_eq2 (x i) hmod2)
        rw [fin24Sum_scale, ← popcount24_vec24Bits_eq_sum 0 x, Int.ofNat_eq_natCast] at hle
        change _ ≤ vec24NormSq x at hle
        omega
    · -- m = 1: all 24 coordinates are odd, so normSq ≥ 24 > 16!
      have hle := fin24Sum_le (fun _ => (1 : Int)) (fun i => x i * x i)
        (fun i => int_sq_ge_of_ne_zero (x i) (by have := hpar i; omega))
      rw [fin24Sum_const] at hle
      change 24 * 1 ≤ vec24NormSq x at hle
      omega
  · omega

/-- **Complete 3-Shape Minimal-Shell Classification of the 24D Conway Leech Lattice (`normSq = 32`):**
    Every minimal vector `x ∈ sqrt(8) * Lambda_24` (`vec24NormSq x = 32`) belongs to EXACTLY ONE
    of Conway's three disjoint geometric shapes:
    1. `LeechShape42 x` (`(±4)^2 0^22`),
    2. `LeechShape28 x` (`(±2)^8 0^16`, support = Golay octad), or
    3. `LeechShape31 x` (`(±3)^1 (±1)^23`). -/
theorem leech24_minimal_shell_three_shapes (x : Vec24) (hx : IsInLeech24 x) (h32 : vec24NormSq x = 32) :
    LeechShape42 x ∨ LeechShape28 x ∨ LeechShape31 x := by
  rcases hx with ⟨m, hm, hpar, _, hgol⟩
  rcases hm with rfl | rfl
  · -- m = 0: check Golay weight w ∈ {0, 8, 12, 16, 24}
    have h4w_le : 4 * (popcount24 (vec24Bits 0 x) : Int) ≤ 32 := by
      have hle := fin24Sum_le
        (fun i => 4 * (if ((x i - 0) / 2) % 2 == 1 then (1 : Int) else 0))
        (fun i => x i * x i)
        (fun i => by
          cases hb : (((x i - 0) / 2) % 2 == 1)
          · simp [int_sq_nonneg]
          · simp only [↓reduceIte, Int.mul_one]
            have hi := hpar i
            have hmod2 : x i % 4 = 2 := by simp [beq_iff_eq] at hb; omega
            exact int_sq_ge_4_of_mod4_eq2 (x i) hmod2)
      rw [fin24Sum_scale, ← popcount24_vec24Bits_eq_sum 0 x, Int.ofNat_eq_natCast] at hle
      change _ ≤ vec24NormSq x at hle
      omega
    have hw := golay_parity_weight_allowed (vec24Bits 0 x) (vec24Bits_lt 0 x) hgol
    rcases hw with hw0 | hw8 | hw12 | hw16 | hw24
    · -- Shape 42: w = 0 -> every coordinate divisible by 4 -> x_i ∈ {-4, 0, 4} and count(|x_i|=4) = 2!
      left
      have hdiv4 : ∀ i : Fin 24, x i % 4 = 0 := by
        intro i
        have hsum0 := popcount24_vec24Bits_eq_sum 0 x
        rw [hw0] at hsum0
        have hzi := fin24Sum_eq_zero_imp (fun k => if ((x k - 0) / 2) % 2 == 1 then (1 : Int) else 0)
          (fun k => by split <;> omega) hsum0.symm i
        have hpi := hpar i
        cases hb : (((x i - 0) / 2) % 2 == 1)
        · simp only [beq_eq_false_iff_ne] at hb; omega
        · rw [hb] at hzi; simp at hzi
      have hvals : ∀ i : Fin 24, x i = -4 ∨ x i = 0 ∨ x i = 4 := by
        intro i
        have hle := fin24Sum_ge_single (fun k => x k * x k) (fun k => int_sq_nonneg (x k)) i
        change x i * x i ≤ vec24NormSq x at hle
        have hd := hdiv4 i
        by_cases hok : x i = -4 ∨ x i = 0 ∨ x i = 4
        · exact hok
        · exfalso
          have hge8 : 8 ≤ x i ∨ x i ≤ -8 := by omega
          have := int_sq_ge_64_of_abs_ge8 (x i) hge8; omega
      refine ⟨hvals, ?_⟩
      have hsq : ∀ i : Fin 24, x i * x i = 16 * (if x i == 4 || x i == -4 then (1 : Int) else 0) := by
        intro i; rcases hvals i with h | h | h <;> (rw [h]; decide)
      have hsum_eq : vec24NormSq x = 16 * (vec24CountAbs 4 x : Int) := by
        change fin24Fold (fun acc i => acc + x i * x i) 0 = _
        rw [fin24Sum_congr _ _ hsq, fin24Sum_scale, ← fin24Count_eq_sum, Int.ofNat_eq_natCast]
        rfl
      omega
    · -- Shape 28: w = 8 -> bit-1 coords are ±2, bit-0 coords are 0!
      right; left
      have hdiff_nn : ∀ i : Fin 24,
          0 ≤ x i * x i - 4 * (if ((x i - 0) / 2) % 2 == 1 then (1 : Int) else 0) := by
        intro i
        cases hb : (((x i - 0) / 2) % 2 == 1)
        · simp [int_sq_nonneg]
        · simp only [↓reduceIte, Int.mul_one]
          have hi := hpar i
          have hmod2 : x i % 4 = 2 := by simp [beq_iff_eq] at hb; omega
          have := int_sq_ge_4_of_mod4_eq2 (x i) hmod2; omega
      have hdiff_zero : fin24Fold (fun acc i => acc + (x i * x i + (-4) * (if ((x i - 0) / 2) % 2 == 1 then (1 : Int) else 0))) 0 = 0 := by
        rw [fin24Sum_add_fn, fin24Sum_scale, ← popcount24_vec24Bits_eq_sum 0 x, hw8]
        change vec24NormSq x + (-4) * 8 = 0
        omega
      have hpt0 := fin24Sum_eq_zero_imp _ (fun i => by have := hdiff_nn i; omega) hdiff_zero
      have hvals : ∀ i : Fin 24, x i = -2 ∨ x i = 0 ∨ x i = 2 := by
        intro i
        have hi := hpt0 i
        have hpi := hpar i
        cases hb : (((x i - 0) / 2) % 2 == 1)
        · rw [hb] at hi; simp at hi
          have : x i = 0 := by
            by_cases h0 : x i = 0
            · exact h0
            · exfalso; have := int_sq_ge_of_ne_zero (x i) h0; omega
          exact Or.inr (Or.inl this)
        · rw [hb] at hi; simp at hi
          have hmod2 : x i % 4 = 2 := by
            rw [ediv2_mod2_eq1_iff (x i) 0 (Or.inl rfl) hpi] at hb
            simp only [Int.sub_zero, beq_iff_eq] at hb; exact hb
          by_cases hge3 : 3 ≤ x i ∨ x i ≤ -3
          · rcases hge3 with h1 | h2
            · have := Int.mul_le_mul h1 h1 (by omega) (by omega); omega
            · have h3 : 3 ≤ -x i := by omega
              have h4 := Int.mul_le_mul h3 h3 (by omega) (by omega)
              have h5 : (-x i) * (-x i) = x i * x i := by grind
              omega
          · omega
      have hcnt : (vec24CountAbs 2 x : Int) = (popcount24 (vec24Bits 0 x) : Int) := by
        rw [← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast, popcount24_vec24Bits_eq_sum 0 x]
        unfold vec24CountAbs
        rw [fin24Count_eq_sum]
        apply fin24Sum_congr; intro i
        rcases hvals i with h | h | h <;> (rw [h]; decide)
      refine ⟨hvals, by omega, hgol, hw8⟩
    · omega
    · omega
    · omega
  · -- m = 1: all 24 coords odd -> x_i ∈ {-3, -1, 1, 3} and count(|x_i|=3) = 1!
    right; right
    have hvals : ∀ i : Fin 24, x i = -3 ∨ x i = -1 ∨ x i = 1 ∨ x i = 3 := by
      intro i
      have hle := fin24Sum_ge_single (fun k => x k * x k - 1)
        (fun k => by have := int_sq_ge_of_ne_zero (x k) (by have := hpar k; omega); omega) i
      have hsum8 : fin24Fold (fun acc k => acc + (x k * x k + (-1))) 0 = 8 := by
        rw [fin24Sum_add_fn, fin24Sum_const]
        change vec24NormSq x + 24 * (-1) = 8
        omega
      have hcongr : fin24Fold (fun acc k => acc + (x k * x k - 1)) 0 = 8 := by
        rw [← hsum8]; apply fin24Sum_congr; intro k; omega
      have hsq_le : x i * x i ≤ 9 := by omega
      have hpi := hpar i
      by_cases hok : x i = -3 ∨ x i = -1 ∨ x i = 1 ∨ x i = 3
      · exact hok
      · exfalso
        have hge5 : 5 ≤ x i ∨ x i ≤ -5 := by omega
        have := int_sq_ge_25_of_abs_ge5 (x i) hge5; omega
    refine ⟨hvals, ?_⟩
    have hsq : ∀ i : Fin 24, x i * x i = 1 + 8 * (if x i == 3 || x i == -3 then (1 : Int) else 0) := by
      intro i; rcases hvals i with h | h | h | h <;> (rw [h]; decide)
    have hsum_eq : vec24NormSq x = 24 + 8 * (vec24CountAbs 3 x : Int) := by
      change fin24Fold (fun acc i => acc + x i * x i) 0 = _
      rw [fin24Sum_congr _ _ hsq, fin24Sum_add_fn, fin24Sum_const, fin24Sum_scale, ← fin24Count_eq_sum, Int.ofNat_eq_natCast]
      rfl
    omega

private theorem fin24_all_of_decide (p : Fin 24 → Bool)
    (h : (List.range 24).all (fun k => if hk : k < 24 then p ⟨k, hk⟩ else true) = true) :
    ∀ i : Fin 24, p i = true := by
  intro i
  have hmem : i.val ∈ List.range 24 := List.mem_range.mpr i.isLt
  have hb := List.all_eq_true.mp h i.val hmem
  simpa [i.isLt] using hb

/-- Concrete witnesses proving all three minimal-shell shapes of `sqrt(8) * Lambda_24` (`normSq = 32`)
    are strictly inhabited (`LeechShape42`, `LeechShape28`, `LeechShape31`). -/
theorem leech24_minimal_witnesses :
    let v42 : Vec24 := fun i => if i.val = 0 ∨ i.val = 1 then 4 else 0
    let octad : Nat := golayRows.getD 1 0
    let v28 : Vec24 := fun i => if ((octad >>> i.val) &&& 1) == 1 then 2 else 0
    let v31 : Vec24 := fun i => if i.val = 0 then -3 else 1
    (IsInLeech24 v42 ∧ vec24NormSq v42 = 32 ∧ LeechShape42 v42) ∧
    (IsInLeech24 v28 ∧ vec24NormSq v28 = 32 ∧ LeechShape28 v28) ∧
    (IsInLeech24 v31 ∧ vec24NormSq v31 = 32 ∧ LeechShape31 v31) := by
  dsimp only
  let v42 : Vec24 := fun i => if i.val = 0 ∨ i.val = 1 then 4 else 0
  let octad : Nat := golayRows.getD 1 0
  let v28 : Vec24 := fun i => if ((octad >>> i.val) &&& 1) == 1 then 2 else 0
  let v31 : Vec24 := fun i => if i.val = 0 then -3 else 1
  have h42_p : ∀ i : Fin 24, v42 i % 2 = 0 := fun i =>
    beq_iff_eq.mp (fin24_all_of_decide (fun k => v42 k % 2 == 0) (by decide) i)
  have h42_v : ∀ i : Fin 24, v42 i = -4 ∨ v42 i = 0 ∨ v42 i = 4 := fun i => by
    dsimp only [v42]; split <;> simp
  have h28_p : ∀ i : Fin 24, v28 i % 2 = 0 := fun i =>
    beq_iff_eq.mp (fin24_all_of_decide (fun k => v28 k % 2 == 0) (by decide) i)
  have h28_v : ∀ i : Fin 24, v28 i = -2 ∨ v28 i = 0 ∨ v28 i = 2 := fun i => by
    dsimp only [v28]; split <;> simp
  have h31_p : ∀ i : Fin 24, v31 i % 2 = 1 := fun i =>
    beq_iff_eq.mp (fin24_all_of_decide (fun k => v31 k % 2 == 1) (by decide) i)
  have h31_v : ∀ i : Fin 24, v31 i = -3 ∨ v31 i = -1 ∨ v31 i = 1 ∨ v31 i = 3 := fun i => by
    dsimp only [v31]; split <;> simp
  exact ⟨⟨⟨0, Or.inl rfl, h42_p, by decide, by decide⟩, by decide, ⟨h42_v, by decide⟩⟩,
         ⟨⟨0, Or.inl rfl, h28_p, by decide, by decide⟩, by decide, ⟨h28_v, by decide, by decide, by decide⟩⟩,
         ⟨⟨1, Or.inr rfl, h31_p, by decide, by decide⟩, by decide, ⟨h31_v, by decide⟩⟩⟩

-- ============================================================================
-- COMPLETE HECKE MULTIPLICATIVITY, PRIME POWERS & INTEGER DELIGNE BOUND (v1.3.0)
-- ============================================================================

/-- **Complete Hecke Multiplicativity, Prime-Power Recurrences & Exact Integer Deligne Prime Bound (`1 ≤ n ≤ 20`, `v1.3.0`):**
    1. For ALL coprime `m, n ≥ 1` with `m * n ≤ 20`, `τ(m * n) = τ(m) * τ(n)`,
    2. For ALL prime powers `p^k ≤ 20` (`4, 8, 16, 9`), `τ(p^k) = τ(p) * τ(p^{k-1}) - p^{11} * τ(p^{k-2})`,
    3. For ALL primes `p ∈ {2, 3, 5, 7, 11, 13, 17, 19}`, Deligne's exact integer bound `τ(p)^2 ≤ 4 * p^{11}` holds! -/
theorem ramanujan_tau_hecke_and_deligne_20 :
    let t := ramanujanTauSeries 21
    ((List.range 20).all fun a =>
      (List.range 20).all fun b =>
        let m := a + 1
        let n := b + 1
        if m * n ≤ 20 ∧ Nat.gcd m n = 1 then t.getD (m * n) 0 == t.getD m 0 * t.getD n 0 else true) = true ∧
    t.getD 4 0 = t.getD 2 0 * t.getD 2 0 - (2 : Int) ^ 11 ∧
    t.getD 8 0 = t.getD 2 0 * t.getD 4 0 - (2 : Int) ^ 11 * t.getD 2 0 ∧
    t.getD 16 0 = t.getD 2 0 * t.getD 8 0 - (2 : Int) ^ 11 * t.getD 4 0 ∧
    t.getD 9 0 = t.getD 3 0 * t.getD 3 0 - (3 : Int) ^ 11 ∧
    ([2, 3, 5, 7, 11, 13, 17, 19].all fun p =>
      decide (t.getD p 0 * t.getD p 0 ≤ 4 * (Int.ofNat p) ^ 11)) = true := by
  dsimp only
  rw [ramanujanTauSeries_21_val]
  decide

-- ============================================================================
-- CONSTRUCTIVE BIJECTION `Fin 196560 ≃ LeechMinVec` (EXACT 24D KISSING NUMBER, v1.3.0)
-- ============================================================================

private def vec24At (x : Vec24) (k : Nat) : Int :=
  if hk : k < 24 then x ⟨k, hk⟩ else 0

private def listIndexOf : List Nat → Nat → Nat
  | [], _ => 0
  | hd :: tl, x => if hd == x then 0 else 1 + listIndexOf tl x

private theorem listIndexOf_lt : ∀ {L : List Nat} {x : Nat}, x ∈ L → listIndexOf L x < L.length
  | [], _, hx => by cases hx
  | hd :: tl, x, hx => by
    simp only [listIndexOf, List.length_cons]
    by_cases h : hd = x
    · subst h; simp
    · have hne : (hd == x) = false := beq_eq_false_iff_ne.mpr h
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | htl
      · exact absurd rfl h
      · have ih := listIndexOf_lt htl; omega

private theorem getD_listIndexOf : ∀ {L : List Nat} {x : Nat}, x ∈ L → L.getD (listIndexOf L x) 0 = x
  | [], _, hx => by cases hx
  | hd :: tl, x, hx => by
    simp only [listIndexOf]
    by_cases h : hd = x
    · subst h; simp
    · have hne : (hd == x) = false := beq_eq_false_iff_ne.mpr h
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | htl
      · exact absurd rfl h
      · rw [Nat.add_comm 1, List.getD_cons_succ]
        exact getD_listIndexOf htl

private theorem listIndexOf_getD : ∀ {L : List Nat} {i : Nat}, L.Nodup → i < L.length → listIndexOf L (L.getD i 0) = i
  | [], _, _, hi => by cases hi
  | hd :: tl, 0, _, _ => by simp [listIndexOf]
  | hd :: tl, i + 1, hnd, hi => by
    rcases List.nodup_cons.mp hnd with ⟨hnotin, htl_nd⟩
    have hi' : i < tl.length := by simpa using hi
    have hget : (hd :: tl).getD (i + 1) 0 = tl.getD i 0 := by simp
    have hmem : tl.getD i 0 ∈ tl := by
      have : tl[i]'hi' ∈ tl := List.getElem_mem hi'
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hne : hd ≠ tl.getD i 0 := fun heq => hnotin (heq ▸ hmem)
    rw [hget]
    simp only [listIndexOf, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    have ih := listIndexOf_getD htl_nd hi'
    omega

private theorem getD_mem_of_lt {L : List Nat} {i : Nat} (hi : i < L.length) : L.getD i 0 ∈ L := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private def suppOfGo (p : Fin 24 → Bool) : (k : Nat) → k ≤ 24 → List Nat
  | 0, _ => []
  | n + 1, hk =>
    let rest := suppOfGo p n (by omega)
    if p ⟨n, by omega⟩ then rest ++ [n] else rest

private def suppOf (p : Fin 24 → Bool) : List Nat := suppOfGo p 24 (Nat.le_refl 24)

private theorem fin24Count_go_add_init (p : Fin 24 → Bool) (k : Nat) (hk : k ≤ 24) (acc : Nat) :
    fin24Fold.go (fun a i => if p i then a + 1 else a) k hk acc =
      acc + fin24Fold.go (fun a i => if p i then a + 1 else a) k hk 0 := by
  induction k generalizing acc with
  | zero => simp [fin24Fold.go]
  | succ n ih =>
    simp only [fin24Fold.go]
    cases p ⟨n, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (by omega) acc]
    · simp only [↓reduceIte]
      rw [ih (by omega) (acc + 1), ih (by omega) 1]
      omega

private theorem suppOfGo_length (p : Fin 24 → Bool) (k : Nat) (hk : k ≤ 24) :
    (suppOfGo p k hk).length = fin24Fold.go (fun a i => if p i then a + 1 else a) k hk 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [suppOfGo, fin24Fold.go]
    cases p ⟨n, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)
    · simp only [↓reduceIte, List.length_append, List.length_singleton]
      rw [fin24Count_go_add_init p n (by omega) 1, ih (by omega)]
      omega

private theorem suppOf_length (p : Fin 24 → Bool) :
    (suppOf p).length = fin24Fold (fun a i => if p i then a + 1 else a) 0 :=
  suppOfGo_length p 24 (Nat.le_refl 24)

private theorem suppOfGo_mem (p : Fin 24 → Bool) (k : Nat) (hk : k ≤ 24) (j : Nat) :
    j ∈ suppOfGo p k hk ↔ ∃ hj : j < k, p ⟨j, by omega⟩ = true := by
  induction k with
  | zero => simp [suppOfGo]
  | succ n ih =>
    simp only [suppOfGo]
    cases hp : p ⟨n, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, ih (by omega)]
      constructor
      · rintro ⟨hj, h⟩; exact ⟨by omega, h⟩
      · rintro ⟨hj, h⟩
        by_cases hjn : j = n
        · subst hjn; simp [hp] at h
        · exact ⟨by omega, h⟩
    · simp only [↓reduceIte, List.mem_append, List.mem_singleton, ih (by omega)]
      constructor
      · rintro (⟨hj, h⟩ | rfl)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, hp⟩
      · rintro ⟨hj, h⟩
        by_cases hjn : j = n
        · exact Or.inr hjn
        · exact Or.inl ⟨by omega, h⟩

private theorem suppOf_mem (p : Fin 24 → Bool) (j : Nat) :
    j ∈ suppOf p ↔ ∃ hj : j < 24, p ⟨j, hj⟩ = true :=
  suppOfGo_mem p 24 (Nat.le_refl 24) j

private theorem suppOfGo_pairwise_lt (p : Fin 24 → Bool) (k : Nat) (hk : k ≤ 24) :
    (suppOfGo p k hk).Pairwise (· < ·) := by
  induction k with
  | zero => simp [suppOfGo]
  | succ n ih =>
    simp only [suppOfGo]
    cases p ⟨n, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)
    · simp only [↓reduceIte]
      refine List.pairwise_append.mpr ⟨ih (by omega), List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      rw [hb]
      exact ((suppOfGo_mem p n (by omega) a).mp ha).1

private theorem suppOf_pairwise_lt (p : Fin 24 → Bool) : (suppOf p).Pairwise (· < ·) :=
  suppOfGo_pairwise_lt p 24 (Nat.le_refl 24)

private theorem suppOf_nodup (p : Fin 24 → Bool) : (suppOf p).Nodup :=
  (suppOf_pairwise_lt p).imp (fun h => Nat.ne_of_lt h)

private theorem suppOf_congr (p q : Fin 24 → Bool) (h : ∀ i, p i = q i) : suppOf p = suppOf q := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 24), suppOfGo p k hk = suppOfGo q k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ n ih =>
      intro hk; simp only [suppOfGo, h ⟨n, by omega⟩, ih (by omega)]
  exact hgo 24 (Nat.le_refl 24)

private theorem fin24Sum_ite_val_eq (t : Nat) (ht : t < 24) (v : Int) :
    fin24Fold (fun acc i => acc + if i.val = t then v else 0) 0 = v := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 24),
      fin24Fold.go (fun acc i => acc + if i.val = t then v else 0) k hk 0 =
        if t < k then v else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [fin24Fold.go]
    | succ n ih =>
      intro hk; simp only [fin24Fold.go]
      rw [fin24Fold_go_add_init (fun i => if i.val = t then v else 0) n (by omega), ih (by omega)]
      by_cases htn : n = t
      · subst htn
        have h1 : ¬ (n < n) := by omega
        have h2 : n < n + 1 := by omega
        simp [h1, h2]
      · by_cases hlt : t < n
        · have h2 : t < n + 1 := by omega
          simp [htn, hlt, h2]
        · have h2 : ¬ (t < n + 1) := by omega
          simp [htn, hlt, h2]
  unfold fin24Fold
  simpa [ht] using hgo 24 (Nat.le_refl 24)

-- ---------- SUB-BIJECTION 1: SHAPE 42 (1,104 = 276 × 4) ----------

private def tri (n : Nat) : Nat := n * (n - 1) / 2

private theorem tri_succ (j : Nat) : tri (j + 1) = tri j + j := by
  unfold tri
  cases j with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by grind
    rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem tri_mono {a b : Nat} (hab : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases h : a = n + 1
    · subst h; exact Nat.le_refl _
    · have := ih (by omega); rw [tri_succ]; omega

private def idxOfPair (i j : Nat) : Nat := tri j + i

private def pairOfIdxGo (j : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0, 1)
  | fuel + 1, p => if p < j then (p, j) else pairOfIdxGo (j + 1) fuel (p - j)

private def pairOfIdx (p : Nat) : Nat × Nat := pairOfIdxGo 1 23 p

private theorem pairOfIdxGo_props (fuel : Nat) :
    ∀ (j p : Nat), 1 ≤ j → p < tri (j + fuel) - tri j →
      (pairOfIdxGo j fuel p).1 < (pairOfIdxGo j fuel p).2 ∧
      (pairOfIdxGo j fuel p).2 < j + fuel ∧
      idxOfPair (pairOfIdxGo j fuel p).1 (pairOfIdxGo j fuel p).2 = tri j + p := by
  induction fuel with
  | zero => intro j p _ hp; simp at hp
  | succ f ih =>
    intro j p hj hp
    simp only [pairOfIdxGo]
    by_cases hlt : p < j
    · simp only [hlt, ↓reduceIte, idxOfPair]
      exact ⟨trivial, by omega, trivial⟩
    · simp only [hlt, ↓reduceIte]
      have hts := tri_succ j
      have hadd : j + 1 + f = j + (f + 1) := by omega
      have hp' : p - j < tri (j + 1 + f) - tri (j + 1) := by rw [hadd, hts]; omega
      have hrec := ih (j + 1) (p - j) (by omega) hp'
      refine ⟨hrec.1, by omega, ?_⟩
      rw [hrec.2.2, hts]; omega

private theorem pairOfIdxGo_inv (fuel : Nat) :
    ∀ (a i j : Nat), 1 ≤ a → a ≤ j → i < j → j < a + fuel →
      pairOfIdxGo a fuel (tri j + i - tri a) = (i, j) := by
  induction fuel with
  | zero => intro a i j _ haj _ hjlt; omega
  | succ f ih =>
    intro a i j ha haj hij hjlt
    simp only [pairOfIdxGo]
    by_cases hEq : a = j
    · subst hEq
      have hsub : tri a + i - tri a = i := by omega
      rw [hsub]; simp [hij]
    · have hle1 : a + 1 ≤ j := by omega
      have hm : tri (a + 1) ≤ tri j := tri_mono hle1
      have hts := tri_succ a
      have hge : ¬ (tri j + i - tri a < a) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : tri j + i - tri a - a = tri j + i - tri (a + 1) := by rw [hts]; omega
      rw [hsub]
      exact ih (a + 1) i j (by omega) hle1 hij (by omega)

private theorem pairOfIdx_props (p : Nat) (hp : p < 276) :
    (pairOfIdx p).1 < (pairOfIdx p).2 ∧ (pairOfIdx p).2 < 24 ∧
    idxOfPair (pairOfIdx p).1 (pairOfIdx p).2 = p := by
  have h := pairOfIdxGo_props 23 1 p (by decide) (by change p < 276 - 0; omega)
  simpa [pairOfIdx, tri] using h

private theorem idxOfPair_props (i j : Nat) (hij : i < j) (hj : j < 24) :
    idxOfPair i j < 276 ∧ pairOfIdx (idxOfPair i j) = (i, j) := by
  have hlt : tri j + i < 276 := by
    have h1 : tri (j + 1) ≤ tri 24 := tri_mono (by omega)
    have h2 : tri (j + 1) = tri j + j := tri_succ j
    have h3 : tri 24 = 276 := by decide
    omega
  refine ⟨hlt, ?_⟩
  have hinv := pairOfIdxGo_inv 23 1 i j (by decide) (by omega) hij (by omega)
  simpa [pairOfIdx, idxOfPair, tri] using hinv

private def shape42Vec (idx : Fin 1104) : Vec24 :=
  let ab := pairOfIdx (idx.val / 4)
  let s := idx.val % 4
  fun i =>
    if i.val = ab.1 then (if s / 2 == 1 then 4 else -4)
    else if i.val = ab.2 then (if s % 2 == 1 then 4 else -4)
    else 0

private def shape42InvVal (x : Vec24) : Nat :=
  let pos := suppOf (fun i => x i == 4 || x i == -4)
  let a := pos.getD 0 0
  let b := pos.getD 1 1
  let s0 := if vec24At x a == 4 then 2 else 0
  let s1 := if vec24At x b == 4 then 1 else 0
  idxOfPair a b * 4 + s0 + s1

private theorem shape42Vec_spec (idx : Fin 1104) :
    IsInLeech24 (shape42Vec idx) ∧ vec24NormSq (shape42Vec idx) = 32 ∧ LeechShape42 (shape42Vec idx) := by
  have hp : idx.val / 4 < 276 := by omega
  have ⟨hab, hb24, _⟩ := pairOfIdx_props (idx.val / 4) hp
  let a := (pairOfIdx (idx.val / 4)).1
  let b := (pairOfIdx (idx.val / 4)).2
  have hab_ne : a ≠ b := Nat.ne_of_lt hab
  let v0 : Int := if idx.val % 4 / 2 == 1 then 4 else -4
  let v1 : Int := if idx.val % 4 % 2 == 1 then 4 else -4
  have hv0 : v0 = 4 ∨ v0 = -4 := by dsimp only [v0]; split <;> simp
  have hv1 : v1 = 4 ∨ v1 = -4 := by dsimp only [v1]; split <;> simp
  have hval : ∀ i : Fin 24, shape42Vec idx i = (if i.val = a then v0 else 0) + (if i.val = b then v1 else 0) := by
    intro i; dsimp only [shape42Vec]
    change (if i.val = a then v0 else if i.val = b then v1 else 0) = _
    by_cases h1 : i.val = a
    · simp only [h1, hab_ne, ↓reduceIte, Int.add_zero]
    · by_cases h2 : i.val = b
      · simp only [h2, hab_ne.symm, ↓reduceIte, Int.zero_add]
      · simp only [h1, h2, ↓reduceIte, Int.add_zero]
  have hpar : ∀ i : Fin 24, shape42Vec idx i % 2 = 0 := by
    intro i; rw [hval i]
    rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> (rw [h0, h1]; split <;> split <;> decide)
  have hsum : vec24Sum (shape42Vec idx) % 8 = 0 := by
    change fin24Fold (fun acc i => acc + shape42Vec idx i) 0 % 8 = 0
    rw [fin24Sum_congr _ _ hval, fin24Sum_add_fn, fin24Sum_ite_val_eq a (by omega) v0,
        fin24Sum_ite_val_eq b hb24 v1]
    rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> (rw [h0, h1]; decide)
  have hbits0 : vec24Bits 0 (shape42Vec idx) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [vec24Bits_testBit, Nat.zero_testBit]
    split
    · next hj =>
      rw [hval ⟨j, hj⟩]
      by_cases h1 : j = a
      · change (((if j = a then v0 else 0) + (if j = b then v1 else 0) - 0) / 2 % 2 == 1) = false
        simp only [h1, hab_ne, ↓reduceIte, Int.add_zero]
        rcases hv0 with h0 | h0 <;> (rw [h0]; decide)
      · by_cases h2 : j = b
        · change (((if j = a then v0 else 0) + (if j = b then v1 else 0) - 0) / 2 % 2 == 1) = false
          simp only [h2, hab_ne.symm, ↓reduceIte, Int.zero_add]
          rcases hv1 with h1' | h1' <;> (rw [h1']; decide)
        · change (((if j = a then v0 else 0) + (if j = b then v1 else 0) - 0) / 2 % 2 == 1) = false
          simp only [h1, h2, ↓reduceIte]; decide
    · rfl
  have hnsq : vec24NormSq (shape42Vec idx) = 32 := by
    have hsq : ∀ i : Fin 24, shape42Vec idx i * shape42Vec idx i =
        (if i.val = a then (16 : Int) else 0) + (if i.val = b then (16 : Int) else 0) := by
      intro i; rw [hval i]
      by_cases h1 : i.val = a
      · simp only [h1, hab_ne, ↓reduceIte, Int.add_zero]
        rcases hv0 with h0 | h0 <;> (rw [h0]; decide)
      · by_cases h2 : i.val = b
        · simp only [h2, hab_ne.symm, ↓reduceIte, Int.zero_add]
          rcases hv1 with h1' | h1' <;> (rw [h1']; decide)
        · simp only [h1, h2, ↓reduceIte]; decide
    change fin24Fold (fun acc i => acc + shape42Vec idx i * shape42Vec idx i) 0 = 32
    rw [fin24Sum_congr _ _ hsq, fin24Sum_add_fn, fin24Sum_ite_val_eq a (by omega) 16,
        fin24Sum_ite_val_eq b hb24 16]
    rfl
  have hshape : LeechShape42 (shape42Vec idx) := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hval i]
      by_cases h1 : i.val = a
      · simp only [h1, hab_ne, ↓reduceIte, Int.add_zero]
        rcases hv0 with h0 | h0 <;> simp [h0]
      · by_cases h2 : i.val = b
        · simp only [h2, hab_ne.symm, ↓reduceIte, Int.zero_add]
          rcases hv1 with h1' | h1' <;> simp [h1']
        · simp only [h1, h2, ↓reduceIte]; simp
    · have hcnt : Int.ofNat (vec24CountAbs 4 (shape42Vec idx)) = Int.ofNat 2 := by
        unfold vec24CountAbs
        rw [fin24Count_eq_sum]
        have hc : ∀ i : Fin 24,
            (if shape42Vec idx i == 4 || shape42Vec idx i == -4 then (1 : Int) else 0) =
            (if i.val = a then 1 else 0) + (if i.val = b then 1 else 0) := by
          intro i; simp only [hval i]
          by_cases h1 : i.val = a
          · simp only [h1, hab_ne, ↓reduceIte, Int.add_zero]
            rcases hv0 with h0 | h0 <;> (rw [h0]; decide)
          · by_cases h2 : i.val = b
            · simp only [h2, hab_ne.symm, ↓reduceIte, Int.zero_add]
              rcases hv1 with h1' | h1' <;> (rw [h1']; decide)
            · simp only [h1, h2, ↓reduceIte]; decide
        rw [fin24Sum_congr _ _ hc, fin24Sum_add_fn, fin24Sum_ite_val_eq a (by omega) 1,
            fin24Sum_ite_val_eq b hb24 1]
        rfl
      exact Int.ofNat.inj hcnt
  refine ⟨⟨0, Or.inl rfl, hpar, hsum, ?_⟩, hnsq, hshape⟩
  rw [hbits0]; exact golay_parity_zero

private theorem list_len2_eq_of_pairwise_lt {L : List Nat} {a b : Nat}
    (hlen : L.length = 2) (hpw : L.Pairwise (· < ·)) (hab : a < b)
    (ha : a ∈ L) (hb : b ∈ L) : L = [a, b] := by
  match L, hlen with
  | [u, v], _ =>
    have huv : u < v := (List.pairwise_cons.mp hpw).1 v (List.mem_singleton_self v)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> try omega
    rfl

private theorem shape42Inv_fwd (idx : Fin 1104) : shape42InvVal (shape42Vec idx) = idx.val := by
  have hp : idx.val / 4 < 276 := by omega
  have ⟨hab, hb24, hidx⟩ := pairOfIdx_props (idx.val / 4) hp
  let a := (pairOfIdx (idx.val / 4)).1
  let b := (pairOfIdx (idx.val / 4)).2
  have hspec := shape42Vec_spec idx
  let pred : Fin 24 → Bool := fun i => shape42Vec idx i == 4 || shape42Vec idx i == -4
  have hlen : (suppOf pred).length = 2 := by
    rw [suppOf_length]; exact hspec.2.2.2
  have hne : b ≠ a := Nat.ne_of_gt hab
  have ha_mem : a ∈ suppOf pred := by
    refine (suppOf_mem pred a).mpr ⟨by omega, ?_⟩
    have h1 : shape42Vec idx ⟨a, by omega⟩ = if idx.val % 4 / 2 == 1 then 4 else -4 := by
      simp [shape42Vec, a]
    simp only [pred, h1]
    cases idx.val % 4 / 2 == 1 <;> decide
  have hb_mem : b ∈ suppOf pred := by
    refine (suppOf_mem pred b).mpr ⟨hb24, ?_⟩
    have hne' : (pairOfIdx (idx.val / 4)).2 ≠ (pairOfIdx (idx.val / 4)).1 := hne
    have h1 : shape42Vec idx ⟨b, hb24⟩ = if idx.val % 4 % 2 == 1 then 4 else -4 := by
      simp [shape42Vec, b, hne']
    simp only [pred, h1]
    cases idx.val % 4 % 2 == 1 <;> decide
  have hpos : suppOf pred = [a, b] :=
    list_len2_eq_of_pairwise_lt hlen (suppOf_pairwise_lt pred) hab ha_mem hb_mem
  unfold shape42InvVal
  change idxOfPair ((suppOf pred).getD 0 0) ((suppOf pred).getD 1 1) * 4 +
    (if vec24At (shape42Vec idx) ((suppOf pred).getD 0 0) == 4 then 2 else 0) +
    (if vec24At (shape42Vec idx) ((suppOf pred).getD 1 1) == 4 then 1 else 0) = idx.val
  rw [hpos]
  have ha24 : a < 24 := by omega
  change idxOfPair a b * 4 + (if vec24At (shape42Vec idx) a == 4 then 2 else 0) +
    (if vec24At (shape42Vec idx) b == 4 then 1 else 0) = idx.val
  rw [hidx]
  have hne' : (pairOfIdx (idx.val / 4)).2 ≠ (pairOfIdx (idx.val / 4)).1 := hne
  have hva : vec24At (shape42Vec idx) a = if idx.val % 4 / 2 == 1 then 4 else -4 := by
    simp [vec24At, ha24, shape42Vec, a]
  have hvb : vec24At (shape42Vec idx) b = if idx.val % 4 % 2 == 1 then 4 else -4 := by
    simp [vec24At, hb24, shape42Vec, b, hne']
  simp only [hva, hvb]
  have hs : idx.val % 4 = 0 ∨ idx.val % 4 = 1 ∨ idx.val % 4 = 2 ∨ idx.val % 4 = 3 := by omega
  rcases hs with h | h | h | h <;> (rw [h]; simp only [Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, show (-4 == (4 : Int)) = false by decide]; omega)

private theorem shape42Fwd_inv (x : Vec24) (h42 : LeechShape42 x) :
    ∃ hlt : shape42InvVal x < 1104, shape42Vec ⟨shape42InvVal x, hlt⟩ = x := by
  let pred : Fin 24 → Bool := fun i => x i == 4 || x i == -4
  have hlen : (suppOf pred).length = 2 := by rw [suppOf_length]; exact h42.2
  have hpw := suppOf_pairwise_lt pred
  match hpos : suppOf pred, hlen, hpw with
  | [a, b], _, hpw' =>
    have hab : a < b := (List.pairwise_cons.mp hpw').1 b (List.mem_singleton_self b)
    have ha_mem : a ∈ suppOf pred := by rw [hpos]; simp
    have hb_mem : b ∈ suppOf pred := by rw [hpos]; simp
    have ⟨ha24, hpa⟩ := (suppOf_mem pred a).mp ha_mem
    have ⟨hb24, hpb⟩ := (suppOf_mem pred b).mp hb_mem
    have ⟨hidx_lt, hpair⟩ := idxOfPair_props a b hab hb24
    have hinv_eq : shape42InvVal x =
        idxOfPair a b * 4 + (if x ⟨a, ha24⟩ == 4 then 2 else 0) + (if x ⟨b, hb24⟩ == 4 then 1 else 0) := by
      unfold shape42InvVal
      change idxOfPair ((suppOf pred).getD 0 0) ((suppOf pred).getD 1 1) * 4 +
        (if vec24At x ((suppOf pred).getD 0 0) == 4 then 2 else 0) +
        (if vec24At x ((suppOf pred).getD 1 1) == 4 then 1 else 0) = _
      rw [hpos]
      simp [vec24At, ha24, hb24]
    have hxa : x ⟨a, ha24⟩ = 4 ∨ x ⟨a, ha24⟩ = -4 := by
      rcases h42.1 ⟨a, ha24⟩ with h | h | h
      · exact Or.inr h
      · dsimp only [pred] at hpa; rw [h] at hpa; simp at hpa
      · exact Or.inl h
    have hxb : x ⟨b, hb24⟩ = 4 ∨ x ⟨b, hb24⟩ = -4 := by
      rcases h42.1 ⟨b, hb24⟩ with h | h | h
      · exact Or.inr h
      · dsimp only [pred] at hpb; rw [h] at hpb; simp at hpb
      · exact Or.inl h
    have hlt : shape42InvVal x < 1104 := by
      rw [hinv_eq]
      rcases hxa with h1 | h1 <;> rcases hxb with h2 | h2 <;> (rw [h1, h2]; simp; omega)
    refine ⟨hlt, ?_⟩
    funext i
    simp only [shape42Vec]
    have hdiv : shape42InvVal x / 4 = idxOfPair a b := by
      rw [hinv_eq]; rcases hxa with h1 | h1 <;> rcases hxb with h2 | h2 <;> (rw [h1, h2]; simp only [beq_self_eq_true, ↓reduceIte, show (-4 == (4 : Int)) = false by decide, Bool.false_eq_true]; omega)
    have hmod : shape42InvVal x % 4 =
        (if x ⟨a, ha24⟩ == 4 then 2 else 0) + (if x ⟨b, hb24⟩ == 4 then 1 else 0) := by
      rw [hinv_eq]; rcases hxa with h1 | h1 <;> rcases hxb with h2 | h2 <;> (rw [h1, h2]; simp only [beq_self_eq_true, ↓reduceIte, show (-4 == (4 : Int)) = false by decide, Bool.false_eq_true]; omega)
    rw [hdiv, hpair, hmod]
    by_cases hi1 : i.val = a
    · have hieq : i = ⟨a, ha24⟩ := Fin.ext hi1
      subst hieq; simp only [↓reduceIte]
      rcases hxa with h1 | h1 <;> rcases hxb with h2 | h2 <;> (rw [h1, h2]; decide)
    · by_cases hi2 : i.val = b
      · have hieq : i = ⟨b, hb24⟩ := Fin.ext hi2
        subst hieq; simp only [hi1, ↓reduceIte]
        rcases hxa with h1 | h1 <;> rcases hxb with h2 | h2 <;> (rw [h1, h2]; decide)
      · simp only [hi1, hi2, ↓reduceIte]
        have hnotmem : i.val ∉ suppOf pred := by rw [hpos]; simp [hi1, hi2]
        rcases h42.1 i with h | h | h
        · exfalso; exact hnotmem ((suppOf_mem pred i.val).mpr ⟨i.isLt, by simp [pred, h]⟩)
        · exact h.symm
        · exfalso; exact hnotmem ((suppOf_mem pred i.val).mpr ⟨i.isLt, by simp [pred, h]⟩)

-- ---------- GOLAY OCTAD LIST (`759` UNIQUE MESSAGES, 0-COMPUTE STRUCTURAL PROOFS) ----------

private def golayOctadMsgsRec : Nat → List Nat → Nat → Nat → List Nat
  | _, [], msg, code => if popcount24 code == 8 then [msg] else []
  | bit, r :: rs, msg, code =>
      golayOctadMsgsRec (bit + 1) rs msg code ++
      golayOctadMsgsRec (bit + 1) rs (msg ||| (1 <<< bit)) (code ^^^ r)

private def golayOctadMsgs : List Nat := golayOctadMsgsRec 0 golayRows 0 0

private theorem golayOctadMsgsRec_length (bit : Nat) (rs : List Nat) (msg code : Nat) :
    (golayOctadMsgsRec bit rs msg code).length = (golayWeightSpectrumRec rs code).2.1 := by
  induction rs generalizing bit msg code with
  | nil =>
    unfold golayOctadMsgsRec golayWeightSpectrumRec
    cases h : popcount24 code with
    | zero => rfl
    | succ n =>
      by_cases h8 : n + 1 = 8
      · rw [h8]; rfl
      · have hne : (n + 1 == 8) = false := beq_eq_false_iff_ne.mpr h8
        rw [hne]
        match n with
        | 7 => omega
        | 11 => rfl
        | 15 => rfl
        | 23 => rfl
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | 12 | 13 | 14 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | _ + 24 => rfl
  | cons r rs ih =>
    simp only [golayOctadMsgsRec, List.length_append, golayWeightSpectrumRec]
    rw [ih (bit + 1) msg code, ih (bit + 1) (msg ||| (1 <<< bit)) (code ^^^ r)]

private theorem golayOctadMsgs_length : golayOctadMsgs.length = 759 := by
  unfold golayOctadMsgs
  rw [golayOctadMsgsRec_length]
  have hs := golay_exact_weight_enumerator.1
  unfold golayWeightSpectrum at hs
  rw [hs]

private theorem testBit_shiftLeft_one (k j : Nat) : (1 <<< k).testBit j = decide (j = k) := by
  simp only [Nat.testBit_shiftLeft]
  by_cases h : k ≤ j
  · by_cases heq : j = k
    · subst heq; simp
    · cases hm : j - k with
      | zero => omega
      | succ m => simp [h, heq, testBit_one_succ]
  · have hne : j ≠ k := by omega
    simp [h, hne]

private theorem golayOctadMsgsRec_spec (bit : Nat) (rs : List Nat) (msg code : Nat)
    (hmsg_hi : ∀ j, bit ≤ j → msg.testBit j = false) :
    (golayOctadMsgsRec bit rs msg code).Nodup ∧
    (∀ m : Nat, m ∈ golayOctadMsgsRec bit rs msg code ↔
      (∀ j, j < bit → m.testBit j = msg.testBit j) ∧
      (∀ j, bit + rs.length ≤ j → m.testBit j = false) ∧
      popcount24 (golayEncode.go m bit rs code) = 8) := by
  induction rs generalizing bit msg code with
  | nil =>
    refine ⟨?_, ?_⟩
    · unfold golayOctadMsgsRec; split <;> simp
    · intro m
      unfold golayOctadMsgsRec golayEncode.go
      simp only [List.length_nil, Nat.add_zero]
      constructor
      · intro hm
        split at hm
        · next h8 =>
          simp only [List.mem_singleton] at hm
          subst hm
          exact ⟨fun _ _ => rfl, hmsg_hi, beq_iff_eq.mp h8⟩
        · cases hm
      · rintro ⟨hlo, hhi, h8⟩
        have hmeq : m = msg := by
          apply Nat.eq_of_testBit_eq; intro j
          by_cases hj : j < bit
          · exact hlo j hj
          · rw [hhi j (by omega), hmsg_hi j (by omega)]
        subst hmeq
        simp [beq_iff_eq.mpr h8]
  | cons r rs ih =>
    have hhi0 : ∀ j, bit + 1 ≤ j → msg.testBit j = false := fun j hj => hmsg_hi j (by omega)
    have hhi1 : ∀ j, bit + 1 ≤ j → (msg ||| (1 <<< bit)).testBit j = false := by
      intro j hj
      simp only [Nat.testBit_or, hmsg_hi j (by omega), testBit_shiftLeft_one, Bool.false_or]
      have : j ≠ bit := by omega
      simp [this]
    have ⟨hnd0, hmem0⟩ := ih (bit + 1) msg code hhi0
    have ⟨hnd1, hmem1⟩ := ih (bit + 1) (msg ||| (1 <<< bit)) (code ^^^ r) hhi1
    refine ⟨?_, ?_⟩
    · unfold golayOctadMsgsRec
      refine List.nodup_append.mpr ⟨hnd0, hnd1, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have bx0 := ((hmem0 x).mp hx).1 bit (by omega)
      have bx1 := ((hmem1 x).mp hy).1 bit (by omega)
      rw [hmsg_hi bit (Nat.le_refl _)] at bx0
      simp only [Nat.testBit_or, testBit_shiftLeft_one, decide_true, Bool.or_true] at bx1
      rw [bx0] at bx1; cases bx1
    · intro m
      simp only [golayOctadMsgsRec, List.mem_append, hmem0 m, hmem1 m, List.length_cons]
      have hcond : (((m >>> bit) &&& 1) == 1) = m.testBit bit := by
        rw [and_one_eq_ite_testBit, Nat.testBit_shiftRight, Nat.add_zero]
        cases m.testBit bit <;> rfl
      have hlen_eq : bit + 1 + rs.length = bit + (rs.length + 1) := by omega
      rw [hlen_eq]
      constructor
      · rintro (⟨hlo, hhi, h8⟩ | ⟨hlo, hhi, h8⟩)
        · have hb : m.testBit bit = false := by
            rw [hlo bit (by omega), hmsg_hi bit (Nat.le_refl _)]
          refine ⟨fun j hj => hlo j (by omega), hhi, ?_⟩
          simp only [golayEncode.go, hcond, hb, Bool.false_eq_true, ↓reduceIte]
          exact h8
        · have hb : m.testBit bit = true := by
            rw [hlo bit (by omega), Nat.testBit_or, testBit_shiftLeft_one]
            simp
          refine ⟨fun j hj => ?_, hhi, ?_⟩
          · have h1 := hlo j (by omega)
            rw [Nat.testBit_or, testBit_shiftLeft_one] at h1
            have hne : j ≠ bit := by omega
            simpa [hne] using h1
          · simp only [golayEncode.go, hcond, hb, ↓reduceIte]
            exact h8
      · rintro ⟨hlo, hhi, h8⟩
        simp only [golayEncode.go, hcond] at h8
        cases hmb : m.testBit bit
        · rw [hmb] at h8; simp only [Bool.false_eq_true, ↓reduceIte] at h8
          left
          refine ⟨fun j hj => ?_, hhi, h8⟩
          by_cases hjb : j = bit
          · subst hjb; rw [hmb, hmsg_hi j (Nat.le_refl _)]
          · exact hlo j (by omega)
        · rw [hmb] at h8; simp only [↓reduceIte] at h8
          right
          refine ⟨fun j hj => ?_, hhi, h8⟩
          rw [Nat.testBit_or, testBit_shiftLeft_one]
          by_cases hjb : j = bit
          · subst hjb; simp [hmb]
          · simp [hlo j (by omega), hjb]

private theorem golayOctadMsgs_nodup : golayOctadMsgs.Nodup :=
  (golayOctadMsgsRec_spec 0 golayRows 0 0 (fun _ _ => Nat.zero_testBit _)).1

private theorem lt_4096_iff_hi_bits_false (m : Nat) :
    m < 4096 ↔ ∀ j, 12 ≤ j → m.testBit j = false := by
  constructor
  · intro hm j hj
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  · intro hhi
    have heq : m = m &&& 4095 := by
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_and]
      by_cases hj : j < 12
      · have h4095 : (4095 : Nat).testBit j = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
                 j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp [h4095]
      · rw [hhi j (by omega)]; simp
    rw [heq]
    have hle := Nat.and_le_right (n := m) (m := 4095)
    omega

private theorem golayOctadMsgs_mem_iff (m : Nat) :
    m ∈ golayOctadMsgs ↔ m < 4096 ∧ popcount24 (golayEncode m) = 8 := by
  have h := (golayOctadMsgsRec_spec 0 golayRows 0 0 (fun _ _ => Nat.zero_testBit _)).2 m
  simp only [Nat.zero_add, golay_generator_self_dual.1] at h
  rw [golayOctadMsgs, h, lt_4096_iff_hi_bits_false]
  constructor
  · rintro ⟨_, hhi, h8⟩; exact ⟨hhi, h8⟩
  · rintro ⟨hhi, h8⟩; exact ⟨fun _ hj => by omega, hhi, h8⟩

-- ---------- SUB-BIJECTION 2: SHAPE 28 (97,152 = 759 × 128) ----------

private def negBit7 (signMask r : Nat) : Bool :=
  if r < 7 then signMask.testBit r else popN 7 signMask % 2 == 1

private def shape28Vec (idx : Fin 97152) : Vec24 :=
  let octIdx := idx.val / 128
  let signMask := idx.val % 128
  let c := golayEncode (golayOctadMsgs.getD octIdx 0)
  let pos := suppOf (fun i => c.testBit i.val)
  fun i =>
    if c.testBit i.val then
      if negBit7 signMask (listIndexOf pos i.val) then -2 else 2
    else 0

private def packSign7 (x : Vec24) (pos : List Nat) : Nat :=
  (if vec24At x (pos.getD 0 0) == -2 then 1 else 0) |||
  (if vec24At x (pos.getD 1 0) == -2 then 2 else 0) |||
  (if vec24At x (pos.getD 2 0) == -2 then 4 else 0) |||
  (if vec24At x (pos.getD 3 0) == -2 then 8 else 0) |||
  (if vec24At x (pos.getD 4 0) == -2 then 16 else 0) |||
  (if vec24At x (pos.getD 5 0) == -2 then 32 else 0) |||
  (if vec24At x (pos.getD 6 0) == -2 then 64 else 0)

private def shape28InvVal (x : Vec24) : Nat :=
  let c := vec24Bits 0 x
  let msg := c &&& 4095
  let octIdx := listIndexOf golayOctadMsgs msg
  let pos := suppOf (fun i => c.testBit i.val)
  octIdx * 128 + packSign7 x pos

private theorem popN7_explicit (m : Nat) :
    popN 7 m =
      (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
      (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
      (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
      (if m.testBit 6 then 1 else 0) := by
  have hbit : ∀ k : Nat, ((m >>> k) &&& 1) = if m.testBit k then 1 else 0 := by
    intro k; rw [and_one_eq_ite_testBit, Nat.testBit_shiftRight, Nat.add_zero]
  have hsh : ∀ a b : Nat, (m >>> a) >>> b = m >>> (a + b) := fun a b => by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_shiftRight]; congr 1; omega
  simp only [popN, Nat.add_zero, hsh]
  have h0 : (m &&& 1) = if m.testBit 0 then 1 else 0 := and_one_eq_ite_testBit m
  rw [h0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6]
  omega

private theorem packSign7_lt (x : Vec24) (pos : List Nat) : packSign7 x pos < 128 := by
  unfold packSign7
  generalize (vec24At x (pos.getD 0 0) == -2) = b0
  generalize (vec24At x (pos.getD 1 0) == -2) = b1
  generalize (vec24At x (pos.getD 2 0) == -2) = b2
  generalize (vec24At x (pos.getD 3 0) == -2) = b3
  generalize (vec24At x (pos.getD 4 0) == -2) = b4
  generalize (vec24At x (pos.getD 5 0) == -2) = b5
  generalize (vec24At x (pos.getD 6 0) == -2) = b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private theorem packSign7_testBit_lt7 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    let v := (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
             (if b3 then 8 else 0) ||| (if b4 then 16 else 0) ||| (if b5 then 32 else 0) |||
             (if b6 then 64 else 0)
    v.testBit 0 = b0 ∧ v.testBit 1 = b1 ∧ v.testBit 2 = b2 ∧ v.testBit 3 = b3 ∧
    v.testBit 4 = b4 ∧ v.testBit 5 = b5 ∧ v.testBit 6 = b6 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private theorem eq_of_lt128_testBits (a b : Nat) (ha : a < 128) (hb : b < 128)
    (h0 : a.testBit 0 = b.testBit 0) (h1 : a.testBit 1 = b.testBit 1)
    (h2 : a.testBit 2 = b.testBit 2) (h3 : a.testBit 3 = b.testBit 3)
    (h4 : a.testBit 4 = b.testBit 4) (h5 : a.testBit 5 = b.testBit 5)
    (h6 : a.testBit 6 = b.testBit 6) : a = b := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 7
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpow : 128 ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)
    have ha' : a.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow)
    have hb' : b.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)
    rw [ha', hb']

private theorem fin24Sum_over_octad (c : Nat) (hpop : popcount24 c = 8) (h : Nat → Int) :
    let pos := suppOf (fun i => c.testBit i.val)
    fin24Fold (fun acc i => acc + if c.testBit i.val then h (listIndexOf pos i.val) else 0) 0 =
      h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 := by
  dsimp only
  let pred : Fin 24 → Bool := fun i => c.testBit i.val
  have hlen : (suppOf pred).length = 8 := by
    have h1 := popN_eq_fin24Sum c
    rw [hpop, ← fin24Count_eq_sum pred, ← suppOf_length pred] at h1
    exact (Int.ofNat.inj h1).symm
  have hnd := suppOf_nodup pred
  match hpos : suppOf pred, hlen, hnd with
  | [p0, p1, p2, p3, p4, p5, p6, p7], _, hnd' =>
    have hlt_all : ∀ k ∈ [p0, p1, p2, p3, p4, p5, p6, p7], k < 24 := fun k hk =>
      ((suppOf_mem pred k).mp (by rw [hpos]; exact hk)).1
    have hp0 : p0 < 24 := hlt_all p0 (by simp); have hp1 : p1 < 24 := hlt_all p1 (by simp)
    have hp2 : p2 < 24 := hlt_all p2 (by simp); have hp3 : p3 < 24 := hlt_all p3 (by simp)
    have hp4 : p4 < 24 := hlt_all p4 (by simp); have hp5 : p5 < 24 := hlt_all p5 (by simp)
    have hp6 : p6 < 24 := hlt_all p6 (by simp); have hp7 : p7 < 24 := hlt_all p7 (by simp)
    rcases List.nodup_cons.mp hnd' with ⟨n0, hnd1⟩
    rcases List.nodup_cons.mp hnd1 with ⟨n1, hnd2⟩
    rcases List.nodup_cons.mp hnd2 with ⟨n2, hnd3⟩
    rcases List.nodup_cons.mp hnd3 with ⟨n3, hnd4⟩
    rcases List.nodup_cons.mp hnd4 with ⟨n4, hnd5⟩
    rcases List.nodup_cons.mp hnd5 with ⟨n5, hnd6⟩
    rcases List.nodup_cons.mp hnd6 with ⟨n6, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n0 n1 n2 n3 n4 n5 n6
    have hpt : ∀ i : Fin 24,
        (if c.testBit i.val then h (listIndexOf [p0, p1, p2, p3, p4, p5, p6, p7] i.val) else 0) =
        (((((((if i.val = p0 then h 0 else 0) + (if i.val = p1 then h 1 else 0)) +
              (if i.val = p2 then h 2 else 0)) + (if i.val = p3 then h 3 else 0)) +
              (if i.val = p4 then h 4 else 0)) + (if i.val = p5 then h 5 else 0)) +
              (if i.val = p6 then h 6 else 0)) + (if i.val = p7 then h 7 else 0) := by
      intro i
      cases htb : c.testBit i.val
      · have hnot : i.val ∉ [p0, p1, p2, p3, p4, p5, p6, p7] := by
          rw [← hpos]; intro hm
          have ⟨_, ht⟩ := (suppOf_mem pred i.val).mp hm
          simp [pred, htb] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        simp [hnot]
      · have hmem : i.val ∈ [p0, p1, p2, p3, p4, p5, p6, p7] := by
          rw [← hpos]; exact (suppOf_mem pred i.val).mpr ⟨i.isLt, htb⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
        · rw [h0]; simp [listIndexOf, n0]
        · rw [h1]; simp [listIndexOf, n0, n1, Ne.symm n0.1]
        · rw [h2]; simp [listIndexOf, n0, n1, n2, Ne.symm n0.2.1, Ne.symm n1.1]
        · rw [h3]; simp [listIndexOf, n0, n1, n2, n3, Ne.symm n0.2.2.1, Ne.symm n1.2.1, Ne.symm n2.1]
        · rw [h4]; simp [listIndexOf, n0, n1, n2, n3, n4, Ne.symm n0.2.2.2.1, Ne.symm n1.2.2.1, Ne.symm n2.2.1, Ne.symm n3.1]
        · rw [h5]; simp [listIndexOf, n0, n1, n2, n3, n4, n5, Ne.symm n0.2.2.2.2.1, Ne.symm n1.2.2.2.1, Ne.symm n2.2.2.1, Ne.symm n3.2.1, Ne.symm n4.1]
        · rw [h6]; simp [listIndexOf, n0, n1, n2, n3, n4, n5, n6, Ne.symm n0.2.2.2.2.2.1, Ne.symm n1.2.2.2.2.1, Ne.symm n2.2.2.2.1, Ne.symm n3.2.2.1, Ne.symm n4.2.1, Ne.symm n5.1]
        · rw [h7]; simp [listIndexOf, n0, n1, n2, n3, n4, n5, n6, Ne.symm n0.2.2.2.2.2.2, Ne.symm n1.2.2.2.2.2, Ne.symm n2.2.2.2.2, Ne.symm n3.2.2.2, Ne.symm n4.2.2, Ne.symm n5.2, Ne.symm n6]
    rw [fin24Sum_congr _ _ hpt]
    rw [fin24Sum_add_fn, fin24Sum_add_fn, fin24Sum_add_fn, fin24Sum_add_fn,
        fin24Sum_add_fn, fin24Sum_add_fn, fin24Sum_add_fn]
    rw [fin24Sum_ite_val_eq p0 hp0, fin24Sum_ite_val_eq p1 hp1,
        fin24Sum_ite_val_eq p2 hp2, fin24Sum_ite_val_eq p3 hp3,
        fin24Sum_ite_val_eq p4 hp4, fin24Sum_ite_val_eq p5 hp5,
        fin24Sum_ite_val_eq p6 hp6, fin24Sum_ite_val_eq p7 hp7]

private theorem shape28Vec_bits0 (idx : Fin 97152) :
    vec24Bits 0 (shape28Vec idx) = golayEncode (golayOctadMsgs.getD (idx.val / 128) 0) := by
  let c := golayEncode (golayOctadMsgs.getD (idx.val / 128) 0)
  have hclt : c < 16777216 := (golayEncode_props _).2.1
  apply Nat.eq_of_testBit_eq; intro j
  rw [vec24Bits_testBit]
  by_cases hj : j < 24
  · simp only [hj, ↓reduceDIte, shape28Vec]
    cases hcb : c.testBit j
    · simp
    · simp only [↓reduceIte]
      cases negBit7 (idx.val % 128) (listIndexOf (suppOf (fun i => c.testBit i.val)) j) <;> decide
  · simp only [hj, ↓reduceDIte]
    have hpow : 16777216 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 24 ≤ j)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hclt hpow)).symm

private theorem shape28Vec_spec (idx : Fin 97152) :
    IsInLeech24 (shape28Vec idx) ∧ vec24NormSq (shape28Vec idx) = 32 ∧ LeechShape28 (shape28Vec idx) := by
  have hoct : idx.val / 128 < golayOctadMsgs.length := by rw [golayOctadMsgs_length]; omega
  let msg := golayOctadMsgs.getD (idx.val / 128) 0
  have hmem : msg ∈ golayOctadMsgs := getD_mem_of_lt hoct
  have ⟨_, hpop⟩ := (golayOctadMsgs_mem_iff msg).mp hmem
  let c := golayEncode msg
  have hbits : vec24Bits 0 (shape28Vec idx) = c := shape28Vec_bits0 idx
  have hgol : golayParityCheck c = true := (golayEncode_props msg).1
  have hpar : ∀ i : Fin 24, shape28Vec idx i % 2 = 0 := by
    intro i; simp only [shape28Vec]
    split
    · split <;> decide
    · decide
  have hsum : vec24Sum (shape28Vec idx) % 8 = 0 := by
    change fin24Fold (fun acc i => acc + shape28Vec idx i) 0 % 8 = 0
    have hsum_eq := fin24Sum_over_octad c hpop (fun r => if negBit7 (idx.val % 128) r then (-2 : Int) else 2)
    change fin24Fold (fun acc i => acc + shape28Vec idx i) 0 = _ at hsum_eq
    rw [hsum_eq]
    simp only [negBit7, show (0 : Nat) < 7 by decide, show (1 : Nat) < 7 by decide,
               show (2 : Nat) < 7 by decide, show (3 : Nat) < 7 by decide,
               show (4 : Nat) < 7 by decide, show (5 : Nat) < 7 by decide,
               show (6 : Nat) < 7 by decide, show ¬ ((7 : Nat) < 7) by decide, ↓reduceIte]
    have hite : ∀ b : Bool, (if b = true then (-2 : Int) else 2) = 2 - 4 * Int.ofNat (if b then 1 else 0) := by
      intro b; cases b <;> decide
    have hpar7 : ∀ n : Nat, (if (n % 2 == 1) = true then (-2 : Int) else 2) = 2 - 4 * Int.ofNat (n % 2) := by
      intro n
      by_cases h : n % 2 = 1
      · simp [h]
      · have h0 : n % 2 = 0 := by omega
        simp [h0]
    rw [hite, hite, hite, hite, hite, hite, hite, hpar7, popN7_explicit]
    simp only [Int.ofNat_eq_natCast]
    omega
  have hnsq : vec24NormSq (shape28Vec idx) = 32 := by
    have hsq : ∀ i : Fin 24, shape28Vec idx i * shape28Vec idx i = 4 * (if c.testBit i.val then (1 : Int) else 0) := by
      intro i; dsimp only [shape28Vec]
      cases (golayEncode (golayOctadMsgs.getD (idx.val / 128) 0)).testBit i.val
      · simp
      · simp only [↓reduceIte, Int.mul_one]
        cases negBit7 (idx.val % 128) (listIndexOf (suppOf (fun k => c.testBit k.val)) i.val) <;> decide
    change fin24Fold (fun acc i => acc + shape28Vec idx i * shape28Vec idx i) 0 = 32
    rw [fin24Sum_congr _ _ hsq, fin24Sum_scale, ← popN_eq_fin24Sum c, hpop]
    decide
  have hshape : LeechShape28 (shape28Vec idx) := by
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · simp only [shape28Vec]
      split
      · split <;> simp
      · simp
    · have hc : Int.ofNat (vec24CountAbs 2 (shape28Vec idx)) = Int.ofNat (popcount24 c) := by
        unfold vec24CountAbs
        rw [fin24Count_eq_sum, popN_eq_fin24Sum c]
        apply fin24Sum_congr; intro i
        have hval_eq : shape28Vec idx i =
            if c.testBit i.val then
              if negBit7 (idx.val % 128) (listIndexOf (suppOf (fun k => c.testBit k.val)) i.val) then -2 else 2
            else 0 := rfl
        simp only [hval_eq]
        cases c.testBit i.val
        · simp
        · simp only [↓reduceIte]
          cases negBit7 (idx.val % 128) (listIndexOf (suppOf (fun k => c.testBit k.val)) i.val) <;> decide
      rw [hpop] at hc; exact Int.ofNat.inj hc
    · rw [hbits]; exact hgol
    · rw [hbits]; exact hpop
  exact ⟨⟨0, Or.inl rfl, hpar, hsum, by rw [hbits]; exact hgol⟩, hnsq, hshape⟩

private theorem shape28Inv_fwd (idx : Fin 97152) : shape28InvVal (shape28Vec idx) = idx.val := by
  have hoct : idx.val / 128 < golayOctadMsgs.length := by rw [golayOctadMsgs_length]; omega
  let msg := golayOctadMsgs.getD (idx.val / 128) 0
  have hmem : msg ∈ golayOctadMsgs := getD_mem_of_lt hoct
  have ⟨hmlt, hpop⟩ := (golayOctadMsgs_mem_iff msg).mp hmem
  let c := golayEncode msg
  have hbits : vec24Bits 0 (shape28Vec idx) = c := shape28Vec_bits0 idx
  have hlow : c &&& 4095 = msg := by
    have h1 := (golayEncode_props msg).2.2
    have h2 : msg &&& 4095 = msg := by
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_and]
      by_cases hj : j < 12
      · have h4095 : (4095 : Nat).testBit j = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
                 j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp [h4095]
      · have hm0 : msg.testBit j = false := (lt_4096_iff_hi_bits_false msg).mp hmlt j (by omega)
        simp [hm0]
    exact h1.trans h2
  have hoct_eq : listIndexOf golayOctadMsgs msg = idx.val / 128 :=
    listIndexOf_getD golayOctadMsgs_nodup hoct
  let pos := suppOf (fun i => c.testBit i.val)
  have hpos_len : pos.length = 8 := by
    have h1 := popN_eq_fin24Sum c
    rw [hpop, ← fin24Count_eq_sum (fun i => c.testBit i.val), ← suppOf_length] at h1
    exact (Int.ofNat.inj h1).symm
  have hpos_nd : pos.Nodup := suppOf_nodup _
  have hbit_at : ∀ r : Nat, r < 7 →
      (vec24At (shape28Vec idx) (pos.getD r 0) == -2) = (idx.val % 128).testBit r := by
    intro r hr
    have hr8 : r < pos.length := by omega
    have hpmem : pos.getD r 0 ∈ pos := getD_mem_of_lt hr8
    have ⟨hp24, hcb⟩ := (suppOf_mem (fun i => c.testBit i.val) (pos.getD r 0)).mp hpmem
    have hidxr : listIndexOf pos (pos.getD r 0) = r := listIndexOf_getD hpos_nd hr8
    have hv : vec24At (shape28Vec idx) (pos.getD r 0) = if (idx.val % 128).testBit r then -2 else 2 := by
      simp only [vec24At, hp24, ↓reduceDIte]
      change (if c.testBit (pos.getD r 0) then if negBit7 (idx.val % 128) (listIndexOf pos (pos.getD r 0)) then -2 else 2 else 0) = _
      simp only [hcb, hidxr, negBit7, hr, ↓reduceIte]
    rw [hv]
    cases (idx.val % 128).testBit r <;> decide
  have hsign_eq : packSign7 (shape28Vec idx) pos = idx.val % 128 := by
    have hlt1 := packSign7_lt (shape28Vec idx) pos
    have hlt2 : idx.val % 128 < 128 := by omega
    have htb := packSign7_testBit_lt7
      (vec24At (shape28Vec idx) (pos.getD 0 0) == -2)
      (vec24At (shape28Vec idx) (pos.getD 1 0) == -2)
      (vec24At (shape28Vec idx) (pos.getD 2 0) == -2)
      (vec24At (shape28Vec idx) (pos.getD 3 0) == -2)
      (vec24At (shape28Vec idx) (pos.getD 4 0) == -2)
      (vec24At (shape28Vec idx) (pos.getD 5 0) == -2)
      (vec24At (shape28Vec idx) (pos.getD 6 0) == -2)
    apply eq_of_lt128_testBits _ _ hlt1 hlt2
    · exact htb.1.trans (hbit_at 0 (by decide))
    · exact htb.2.1.trans (hbit_at 1 (by decide))
    · exact htb.2.2.1.trans (hbit_at 2 (by decide))
    · exact htb.2.2.2.1.trans (hbit_at 3 (by decide))
    · exact htb.2.2.2.2.1.trans (hbit_at 4 (by decide))
    · exact htb.2.2.2.2.2.1.trans (hbit_at 5 (by decide))
    · exact htb.2.2.2.2.2.2.trans (hbit_at 6 (by decide))
  unfold shape28InvVal
  dsimp only
  rw [hbits, hlow, hoct_eq]
  change idx.val / 128 * 128 + packSign7 (shape28Vec idx) pos = idx.val
  rw [hsign_eq]
  omega

private theorem shape28Fwd_inv (x : Vec24) (hx : IsInLeech24 x) (h28 : LeechShape28 x) :
    ∃ hlt : shape28InvVal x < 97152, shape28Vec ⟨shape28InvVal x, hlt⟩ = x := by
  have hsum_x : vec24Sum x % 8 = 0 := by
    rcases hx with ⟨m, hm, hpar, hsum, _⟩
    have h0 : x ⟨0, by decide⟩ % 2 = 0 := by
      rcases h28.1 ⟨0, by decide⟩ with h | h | h <;> (rw [h]; decide)
    have hm0 : m = 0 := by have := hpar ⟨0, by decide⟩; omega
    subst hm0; exact hsum
  let c := vec24Bits 0 x
  let msg := c &&& 4095
  have hce : c = golayEncode msg := (golay_parity_equiv_encode c (vec24Bits_lt 0 x)).mp h28.2.2.1
  have hmlt : msg < 4096 := by
    have := Nat.and_le_right (n := c) (m := 4095); omega
  have hmsg_mem : msg ∈ golayOctadMsgs :=
    (golayOctadMsgs_mem_iff msg).mpr ⟨hmlt, by rw [← hce]; exact h28.2.2.2⟩
  let octIdx := listIndexOf golayOctadMsgs msg
  have hoct_lt : octIdx < 759 := by
    rw [← golayOctadMsgs_length]; exact listIndexOf_lt hmsg_mem
  let pos := suppOf (fun i => c.testBit i.val)
  have hsign_lt : packSign7 x pos < 128 := packSign7_lt x pos
  have hlt : shape28InvVal x < 97152 := by
    change octIdx * 128 + packSign7 x pos < 97152; omega
  refine ⟨hlt, ?_⟩
  let y := shape28Vec ⟨shape28InvVal x, hlt⟩
  have hdiv : shape28InvVal x / 128 = octIdx := by
    change (octIdx * 128 + packSign7 x pos) / 128 = octIdx; omega
  have hmod : shape28InvVal x % 128 = packSign7 x pos := by
    change (octIdx * 128 + packSign7 x pos) % 128 = packSign7 x pos; omega
  have hmsg_rec : golayOctadMsgs.getD octIdx 0 = msg := getD_listIndexOf hmsg_mem
  have hy_def : ∀ i : Fin 24, y i =
      if c.testBit i.val then
        if negBit7 (packSign7 x pos) (listIndexOf pos i.val) then -2 else 2
      else 0 := by
    intro i; dsimp only [y, shape28Vec]
    rw [hdiv, hmod, hmsg_rec, ← hce]
  have hy_sum : vec24Sum y % 8 = 0 := by
    have hs := (shape28Vec_spec ⟨shape28InvVal x, hlt⟩).1
    rcases hs with ⟨m, hm, hpar, hsum, _⟩
    have h0 : y ⟨0, by decide⟩ % 2 = 0 := by
      rw [hy_def ⟨0, by decide⟩]; split
      · split <;> decide
      · decide
    have hm0 : m = 0 := by
      have hp0 := hpar ⟨0, by decide⟩
      change y ⟨0, by decide⟩ % 2 = m at hp0
      omega
    subst hm0; exact hsum
  have hpos_len : pos.length = 8 := by
    have h1 := popN_eq_fin24Sum c
    rw [h28.2.2.2, ← fin24Count_eq_sum (fun i => c.testBit i.val), ← suppOf_length] at h1
    exact (Int.ofNat.inj h1).symm
  have hpos_nd : pos.Nodup := suppOf_nodup _
  have hx_zero_iff : ∀ i : Fin 24, c.testBit i.val = false → x i = 0 := by
    intro i hcf
    have hb := vec24Bits_testBit 0 x i.val
    simp only [i.isLt, ↓reduceDIte] at hb
    rw [hb] at hcf
    rcases h28.1 i with h | h | h
    · rw [h] at hcf; simp at hcf
    · exact h
    · rw [h] at hcf; simp at hcf
  have hx_nz_iff : ∀ i : Fin 24, c.testBit i.val = true → x i = -2 ∨ x i = 2 := by
    intro i hct
    have hb := vec24Bits_testBit 0 x i.val
    simp only [i.isLt, ↓reduceDIte] at hb
    rw [hb] at hct
    rcases h28.1 i with h | h | h
    · exact Or.inl h
    · rw [h] at hct; simp at hct
    · exact Or.inr h
  have htb7 := packSign7_testBit_lt7
    (vec24At x (pos.getD 0 0) == -2) (vec24At x (pos.getD 1 0) == -2)
    (vec24At x (pos.getD 2 0) == -2) (vec24At x (pos.getD 3 0) == -2)
    (vec24At x (pos.getD 4 0) == -2) (vec24At x (pos.getD 5 0) == -2)
    (vec24At x (pos.getD 6 0) == -2)
  have hagree_ne7 : ∀ i : Fin 24, i.val ≠ pos.getD 7 0 → y i = x i := by
    intro i hne7
    rw [hy_def i]
    cases hct : c.testBit i.val
    · exact (hx_zero_iff i hct).symm
    · simp only [↓reduceIte]
      have himem : i.val ∈ pos := (suppOf_mem (fun k => c.testBit k.val) i.val).mpr ⟨i.isLt, hct⟩
      have hidx_lt : listIndexOf pos i.val < 8 := by rw [← hpos_len]; exact listIndexOf_lt himem
      have hidx_ne7 : listIndexOf pos i.val ≠ 7 := by
        intro h7
        have hget := getD_listIndexOf himem
        rw [h7] at hget
        exact hne7 hget.symm
      have hidx_lt7 : listIndexOf pos i.val < 7 := by omega
      have hget : pos.getD (listIndexOf pos i.val) 0 = i.val := getD_listIndexOf himem
      have htb_r : (packSign7 x pos).testBit (listIndexOf pos i.val) = (x i == -2) := by
        unfold packSign7
        have hcases : listIndexOf pos i.val = 0 ∨ listIndexOf pos i.val = 1 ∨ listIndexOf pos i.val = 2 ∨
                      listIndexOf pos i.val = 3 ∨ listIndexOf pos i.val = 4 ∨ listIndexOf pos i.val = 5 ∨
                      listIndexOf pos i.val = 6 := by omega
        rcases hcases with hr | hr | hr | hr | hr | hr | hr
        · rw [hr, htb7.1]; rw [hr] at hget; rw [hget]; simp [vec24At, i.isLt]
        · rw [hr, htb7.2.1]; rw [hr] at hget; rw [hget]; simp [vec24At, i.isLt]
        · rw [hr, htb7.2.2.1]; rw [hr] at hget; rw [hget]; simp [vec24At, i.isLt]
        · rw [hr, htb7.2.2.2.1]; rw [hr] at hget; rw [hget]; simp [vec24At, i.isLt]
        · rw [hr, htb7.2.2.2.2.1]; rw [hr] at hget; rw [hget]; simp [vec24At, i.isLt]
        · rw [hr, htb7.2.2.2.2.2.1]; rw [hr] at hget; rw [hget]; simp [vec24At, i.isLt]
        · rw [hr, htb7.2.2.2.2.2.2]; rw [hr] at hget; rw [hget]; simp [vec24At, i.isLt]
      simp only [negBit7, hidx_lt7, ↓reduceIte, htb_r]
      rcases hx_nz_iff i hct with h | h <;> (rw [h]; decide)
  -- At the 8th octad position `p7 = pos.getD 7 0`, `vec24Sum y % 8 = 0 = vec24Sum x % 8` forces `y p7 = x p7`!
  have hp7_mem : pos.getD 7 0 ∈ pos := getD_mem_of_lt (by omega)
  have ⟨hp7_24, hp7_ct⟩ := (suppOf_mem (fun k => c.testBit k.val) (pos.getD 7 0)).mp hp7_mem
  have hdiff_sum : vec24Sum y - vec24Sum x = y ⟨pos.getD 7 0, hp7_24⟩ - x ⟨pos.getD 7 0, hp7_24⟩ := by
    have hsub : fin24Fold (fun acc i => acc + (y i + (-1) * x i)) 0 =
        y ⟨pos.getD 7 0, hp7_24⟩ - x ⟨pos.getD 7 0, hp7_24⟩ := by
      have hpt : ∀ i : Fin 24, y i + (-1) * x i =
          if i.val = pos.getD 7 0 then y ⟨pos.getD 7 0, hp7_24⟩ - x ⟨pos.getD 7 0, hp7_24⟩ else 0 := by
        intro i
        by_cases h7 : i.val = pos.getD 7 0
        · have hieq : i = ⟨pos.getD 7 0, hp7_24⟩ := Fin.ext h7
          subst hieq; simp only [↓reduceIte]; omega
        · simp only [h7, ↓reduceIte]; rw [hagree_ne7 i h7]; omega
      rw [fin24Sum_congr _ _ hpt, fin24Sum_ite_val_eq (pos.getD 7 0) hp7_24]
    rw [fin24Sum_add_fn, fin24Sum_scale] at hsub
    change vec24Sum y + (-1) * vec24Sum x = _ at hsub
    omega
  have hy7 : y ⟨pos.getD 7 0, hp7_24⟩ = -2 ∨ y ⟨pos.getD 7 0, hp7_24⟩ = 2 := by
    rw [hy_def ⟨pos.getD 7 0, hp7_24⟩]; simp only [hp7_ct, ↓reduceIte]; split <;> simp
  have hx7 : x ⟨pos.getD 7 0, hp7_24⟩ = -2 ∨ x ⟨pos.getD 7 0, hp7_24⟩ = 2 := hx_nz_iff _ hp7_ct
  have h7_eq : y ⟨pos.getD 7 0, hp7_24⟩ = x ⟨pos.getD 7 0, hp7_24⟩ := by
    rcases hy7 with h1 | h1 <;> rcases hx7 with h2 | h2 <;> (rw [h1, h2] at hdiff_sum; omega)
  funext i
  by_cases h7 : i.val = pos.getD 7 0
  · have hieq : i = ⟨pos.getD 7 0, hp7_24⟩ := Fin.ext h7
    subst hieq; exact h7_eq
  · exact hagree_ne7 i h7

-- ---------- SUB-BIJECTION 3: SHAPE 31 (98,304 = 24 × 4096) ----------

private def shape31Vec (idx : Fin 98304) : Vec24 :=
  let k := idx.val / 4096
  let c := golayEncode (idx.val % 4096)
  fun i =>
    if i.val = k then (if c.testBit i.val then 3 else -3)
    else (if c.testBit i.val then -1 else 1)

private def shape31InvVal (x : Vec24) : Nat :=
  let pos := suppOf (fun i => x i == 3 || x i == -3)
  let k := pos.getD 0 0
  let msg := vec24Bits 1 x &&& 4095
  k * 4096 + msg

private theorem shape31Vec_bits1 (idx : Fin 98304) :
    vec24Bits 1 (shape31Vec idx) = golayEncode (idx.val % 4096) := by
  let c := golayEncode (idx.val % 4096)
  have hclt : c < 16777216 := (golayEncode_props _).2.1
  apply Nat.eq_of_testBit_eq; intro j
  rw [vec24Bits_testBit]
  by_cases hj : j < 24
  · simp only [hj, ↓reduceDIte, shape31Vec]
    split
    · cases c.testBit j <;> decide
    · cases c.testBit j <;> decide
  · simp only [hj, ↓reduceDIte]
    have hpow : 16777216 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 24 ≤ j)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hclt hpow)).symm

private theorem shape31Vec_spec (idx : Fin 98304) :
    IsInLeech24 (shape31Vec idx) ∧ vec24NormSq (shape31Vec idx) = 32 ∧ LeechShape31 (shape31Vec idx) := by
  let k := idx.val / 4096
  have hk24 : k < 24 := by omega
  let c := golayEncode (idx.val % 4096)
  have hbits : vec24Bits 1 (shape31Vec idx) = c := shape31Vec_bits1 idx
  have hgol : golayParityCheck c = true := (golayEncode_props _).1
  have hclt : c < 16777216 := (golayEncode_props _).2.1
  have hw := golay_parity_weight_allowed c hclt hgol
  have hw4 : Int.ofNat (popcount24 c) % 4 = 0 := by
    rcases hw with h | h | h | h | h <;> (rw [h]; decide)
  have hpar : ∀ i : Fin 24, shape31Vec idx i % 2 = 1 := by
    intro i; simp only [shape31Vec]; split <;> (split <;> decide)
  have hsum : vec24Sum (shape31Vec idx) % 8 = 4 := by
    have hpt : ∀ i : Fin 24, shape31Vec idx i =
        ((1 : Int) + (-2) * (if c.testBit i.val then 1 else 0)) +
        (if i.val = k then (if c.testBit k then 4 else -4) else 0) := by
      intro i
      change (if i.val = k then if c.testBit i.val then 3 else -3 else if c.testBit i.val then -1 else 1) = _
      by_cases hik : i.val = k
      · simp only [hik, ↓reduceIte]
        cases c.testBit k <;> decide
      · simp only [hik, ↓reduceIte]
        cases c.testBit i.val <;> decide
    change fin24Fold (fun acc i => acc + shape31Vec idx i) 0 % 8 = 4
    rw [fin24Sum_congr _ _ hpt, fin24Sum_add_fn, fin24Sum_add_fn, fin24Sum_const,
        fin24Sum_scale, ← popN_eq_fin24Sum c, fin24Sum_ite_val_eq k hk24]
    cases c.testBit k <;> simp <;> omega
  have hnsq : vec24NormSq (shape31Vec idx) = 32 := by
    have hsq : ∀ i : Fin 24, shape31Vec idx i * shape31Vec idx i =
        (1 : Int) + (if i.val = k then 8 else 0) := by
      intro i
      have hval_eq : shape31Vec idx i =
          if i.val = k then if c.testBit i.val then 3 else -3 else if c.testBit i.val then -1 else 1 := rfl
      rw [hval_eq]
      by_cases hik : i.val = k
      · simp only [hik, ↓reduceIte]
        cases c.testBit k <;> decide
      · simp only [hik, ↓reduceIte]
        cases c.testBit i.val <;> decide
    change fin24Fold (fun acc i => acc + shape31Vec idx i * shape31Vec idx i) 0 = 32
    rw [fin24Sum_congr _ _ hsq, fin24Sum_add_fn, fin24Sum_const, fin24Sum_ite_val_eq k hk24]
    rfl
  have hshape : LeechShape31 (shape31Vec idx) := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [shape31Vec]; split <;> (split <;> simp)
    · have hc : Int.ofNat (vec24CountAbs 3 (shape31Vec idx)) = Int.ofNat 1 := by
        unfold vec24CountAbs; rw [fin24Count_eq_sum]
        have hpt : ∀ i : Fin 24,
            (if shape31Vec idx i == 3 || shape31Vec idx i == -3 then (1 : Int) else 0) =
            (if i.val = k then 1 else 0) := by
          intro i
          have hval_eq : shape31Vec idx i =
              if i.val = k then if c.testBit i.val then 3 else -3 else if c.testBit i.val then -1 else 1 := rfl
          simp only [hval_eq]
          by_cases hik : i.val = k
          · simp only [hik, ↓reduceIte]
            cases c.testBit k <;> decide
          · simp only [hik, ↓reduceIte]
            cases c.testBit i.val <;> decide
        rw [fin24Sum_congr _ _ hpt, fin24Sum_ite_val_eq k hk24]
        rfl
      exact Int.ofNat.inj hc
  exact ⟨⟨1, Or.inr rfl, hpar, hsum, by rw [hbits]; exact hgol⟩, hnsq, hshape⟩

private theorem shape31Inv_fwd (idx : Fin 98304) : shape31InvVal (shape31Vec idx) = idx.val := by
  let k := idx.val / 4096
  have hk24 : k < 24 := by omega
  have hmlt : idx.val % 4096 < 4096 := by omega
  have hbits : vec24Bits 1 (shape31Vec idx) = golayEncode (idx.val % 4096) := shape31Vec_bits1 idx
  have hlow : golayEncode (idx.val % 4096) &&& 4095 = idx.val % 4096 := by
    have h1 := (golayEncode_props (idx.val % 4096)).2.2
    have h2 : (idx.val % 4096) &&& 4095 = idx.val % 4096 := by
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_and]
      by_cases hj : j < 12
      · have h4095 : (4095 : Nat).testBit j = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
                 j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        simp [h4095]
      · have hm0 : (idx.val % 4096).testBit j = false := (lt_4096_iff_hi_bits_false _).mp hmlt j (by omega)
        simp [hm0]
    exact h1.trans h2
  let pred : Fin 24 → Bool := fun i => shape31Vec idx i == 3 || shape31Vec idx i == -3
  have hlen : (suppOf pred).length = 1 := by
    rw [suppOf_length]; exact (shape31Vec_spec idx).2.2.2
  have hk_mem : k ∈ suppOf pred := by
    refine (suppOf_mem pred k).mpr ⟨hk24, ?_⟩
    have h1 : shape31Vec idx ⟨k, hk24⟩ = if (golayEncode (idx.val % 4096)).testBit k then 3 else -3 := by
      simp [shape31Vec, k]
    simp only [pred, h1]
    cases (golayEncode (idx.val % 4096)).testBit k <;> decide
  have hpos : suppOf pred = [k] := by
    match h : suppOf pred, hlen with
    | [u], _ =>
      rw [h] at hk_mem
      simp only [List.mem_singleton] at hk_mem
      subst hk_mem; rfl
  unfold shape31InvVal
  change (suppOf pred).getD 0 0 * 4096 + (vec24Bits 1 (shape31Vec idx) &&& 4095) = idx.val
  rw [hpos, hbits, hlow]
  simp only [List.getD_cons_zero]
  omega

private theorem shape31Fwd_inv (x : Vec24) (hx : IsInLeech24 x) (h31 : LeechShape31 x) :
    ∃ hlt : shape31InvVal x < 98304, shape31Vec ⟨shape31InvVal x, hlt⟩ = x := by
  have hgol : golayParityCheck (vec24Bits 1 x) = true := by
    rcases hx with ⟨m, hm, hpar, _, hg⟩
    have h0 : x ⟨0, by decide⟩ % 2 = 1 := by
      rcases h31.1 ⟨0, by decide⟩ with h | h | h | h <;> (rw [h]; decide)
    have hm1 : m = 1 := by have := hpar ⟨0, by decide⟩; omega
    subst hm1; exact hg
  let c := vec24Bits 1 x
  let msg := c &&& 4095
  have hce : c = golayEncode msg := (golay_parity_equiv_encode c (vec24Bits_lt 1 x)).mp hgol
  have hmlt : msg < 4096 := by have := Nat.and_le_right (n := c) (m := 4095); omega
  let pred : Fin 24 → Bool := fun i => x i == 3 || x i == -3
  have hlen : (suppOf pred).length = 1 := by rw [suppOf_length]; exact h31.2
  match hpos : suppOf pred, hlen with
  | [k], _ =>
    have hk_mem : k ∈ suppOf pred := by rw [hpos]; simp
    have ⟨hk24, hpk⟩ := (suppOf_mem pred k).mp hk_mem
    have hinv_eq : shape31InvVal x = k * 4096 + msg := by
      unfold shape31InvVal
      change (suppOf pred).getD 0 0 * 4096 + msg = k * 4096 + msg
      rw [hpos]; rfl
    have hlt : shape31InvVal x < 98304 := by rw [hinv_eq]; omega
    refine ⟨hlt, ?_⟩
    funext i
    simp only [shape31Vec]
    have hdiv : shape31InvVal x / 4096 = k := by rw [hinv_eq]; omega
    have hmod : shape31InvVal x % 4096 = msg := by rw [hinv_eq]; omega
    rw [hdiv, hmod, ← hce]
    have hbi := vec24Bits_testBit 1 x i.val
    simp only [i.isLt, ↓reduceDIte] at hbi
    change (if i.val = k then if c.testBit i.val then 3 else -3 else if c.testBit i.val then -1 else 1) = x i
    rw [show c.testBit i.val = (((x i - 1) / 2) % 2 == 1) from hbi]
    by_cases hik : i.val = k
    · simp only [hik, ↓reduceIte]
      have hieq : i = ⟨k, hk24⟩ := Fin.ext hik
      subst hieq
      rcases h31.1 ⟨k, hk24⟩ with h | h | h | h
      · rw [h]; decide
      · dsimp only [pred] at hpk; rw [h] at hpk; simp at hpk
      · dsimp only [pred] at hpk; rw [h] at hpk; simp at hpk
      · rw [h]; decide
    · simp only [hik, ↓reduceIte]
      have hnot : i.val ∉ suppOf pred := by rw [hpos]; simp [hik]
      rcases h31.1 i with h | h | h | h
      · exfalso; exact hnot ((suppOf_mem pred i.val).mpr ⟨i.isLt, by simp [pred, h]⟩)
      · rw [h]; decide
      · rw [h]; decide
      · exfalso; exact hnot ((suppOf_mem pred i.val).mpr ⟨i.isLt, by simp [pred, h]⟩)

-- ---------- SHAPE DISJOINTNESS & MASTER BIJECTION `Fin 196560 ≃ LeechMinVec` ----------

private theorem countAbs_zero_of_all_ne (x : Vec24) (k : Int) (h : ∀ i : Fin 24, x i ≠ k ∧ x i ≠ -k) :
    vec24CountAbs k x = 0 := by
  have hc : Int.ofNat (vec24CountAbs k x) = Int.ofNat 0 := by
    unfold vec24CountAbs; rw [fin24Count_eq_sum]
    have hpt : ∀ i : Fin 24, (if x i == k || x i == -k then (1 : Int) else 0) = 0 := by
      intro i
      have ⟨h1, h2⟩ := h i
      simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
    rw [fin24Sum_congr _ _ hpt, fin24Sum_const]; decide
  exact Int.ofNat.inj hc

/-- **Constructive 196,560-Element Kissing-Number Bijection for the 24D Conway Leech Lattice (`v1.3.0`):**
    There exist explicit inverse functions `f : Fin 196560 → LeechMinVec` and `g : LeechMinVec → Fin 196560`
    between `Fin 196560` and `{ x ∈ sqrt(8) * Lambda_24 : ‖x‖² = 32 }` proving `g (f i) = i` and `f (g x) = x`!
    This upgrades Conway's 3-shape classification + arithmetic sum into an exact machine-checked bijection
    directly on the actual 24-dimensional lattice `sqrt(8) * Lambda_24 ⊂ Z^24`. -/
theorem leech24_minimal_shell_card_196560 :
    ∃ (f : Fin 196560 → LeechMinVec) (g : LeechMinVec → Fin 196560),
      (∀ i : Fin 196560, g (f i) = i) ∧ (∀ x : LeechMinVec, f (g x) = x) := by
  let f : Fin 196560 → LeechMinVec := fun i =>
    if h1 : i.val < 1104 then
      let s := shape42Vec_spec ⟨i.val, h1⟩
      ⟨shape42Vec ⟨i.val, h1⟩, s.1, s.2.1⟩
    else if h2 : i.val < 98256 then
      let s := shape28Vec_spec ⟨i.val - 1104, by omega⟩
      ⟨shape28Vec ⟨i.val - 1104, by omega⟩, s.1, s.2.1⟩
    else
      let s := shape31Vec_spec ⟨i.val - 98256, by omega⟩
      ⟨shape31Vec ⟨i.val - 98256, by omega⟩, s.1, s.2.1⟩
  let g : LeechMinVec → Fin 196560 := fun x =>
    if h4 : vec24CountAbs 4 x.val = 2 then
      if hlt : shape42InvVal x.val < 1104 then ⟨shape42InvVal x.val, by omega⟩ else ⟨0, by decide⟩
    else if h2 : vec24CountAbs 2 x.val = 8 then
      if hlt : shape28InvVal x.val < 97152 then ⟨1104 + shape28InvVal x.val, by omega⟩ else ⟨0, by decide⟩
    else
      if hlt : shape31InvVal x.val < 98304 then ⟨98256 + shape31InvVal x.val, by omega⟩ else ⟨0, by decide⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro i
    apply Fin.ext
    by_cases h1 : i.val < 1104
    · have hs := (shape42Vec_spec ⟨i.val, h1⟩).2.2
      have hinv := shape42Inv_fwd ⟨i.val, h1⟩
      simp only [f, g, h1, ↓reduceDIte, hs.2, hinv]
    · by_cases h2 : i.val < 98256
      · have hs := (shape28Vec_spec ⟨i.val - 1104, by omega⟩).2.2
        have h4 : vec24CountAbs 4 (shape28Vec ⟨i.val - 1104, by omega⟩) = 0 :=
          countAbs_zero_of_all_ne _ 4 (fun k => by rcases hs.1 k with h | h | h <;> rw [h] <;> decide)
        have hinv := shape28Inv_fwd ⟨i.val - 1104, by omega⟩
        have hlt' : i.val - 1104 < 97152 := by omega
        simp only [f, g, h1, h2, ↓reduceDIte, h4, show (0 : Nat) ≠ 2 by decide, hs.2.1, hinv, hlt']
        omega
      · have hs := (shape31Vec_spec ⟨i.val - 98256, by omega⟩).2.2
        have h4 : vec24CountAbs 4 (shape31Vec ⟨i.val - 98256, by omega⟩) = 0 :=
          countAbs_zero_of_all_ne _ 4 (fun k => by rcases hs.1 k with h | h | h | h <;> rw [h] <;> decide)
        have h2c : vec24CountAbs 2 (shape31Vec ⟨i.val - 98256, by omega⟩) = 0 :=
          countAbs_zero_of_all_ne _ 2 (fun k => by rcases hs.1 k with h | h | h | h <;> rw [h] <;> decide)
        have hinv := shape31Inv_fwd ⟨i.val - 98256, by omega⟩
        have hlt' : i.val - 98256 < 98304 := by omega
        simp only [f, g, h1, h2, ↓reduceDIte, h4, h2c, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 8 by decide, hinv, hlt']
        omega
  · intro x
    apply Subtype.ext
    rcases leech24_minimal_shell_three_shapes x.val x.property.1 x.property.2 with h42 | h28 | h31
    · have ⟨hlt, heq⟩ := shape42Fwd_inv x.val h42
      simp only [g, h42.2, ↓reduceDIte, hlt, f]
      exact heq
    · have h4 : vec24CountAbs 4 x.val = 0 :=
        countAbs_zero_of_all_ne _ 4 (fun k => by rcases h28.1 k with h | h | h <;> rw [h] <;> decide)
      have ⟨hlt, heq⟩ := shape28Fwd_inv x.val x.property.1 h28
      have hge : ¬ (1104 + shape28InvVal x.val < 1104) := by omega
      have hlt2 : 1104 + shape28InvVal x.val < 98256 := by omega
      simp only [g, h4, show (0 : Nat) ≠ 2 by decide, h28.2.1, ↓reduceDIte, hlt, f, hge, hlt2]
      simpa [Nat.add_sub_cancel_left] using heq
    · have h4 : vec24CountAbs 4 x.val = 0 :=
        countAbs_zero_of_all_ne _ 4 (fun k => by rcases h31.1 k with h | h | h | h <;> rw [h] <;> decide)
      have h2 : vec24CountAbs 2 x.val = 0 :=
        countAbs_zero_of_all_ne _ 2 (fun k => by rcases h31.1 k with h | h | h | h <;> rw [h] <;> decide)
      have ⟨hlt, heq⟩ := shape31Fwd_inv x.val x.property.1 h31
      have hge1 : ¬ (98256 + shape31InvVal x.val < 1104) := by omega
      have hge2 : ¬ (98256 + shape31InvVal x.val < 98256) := by omega
      simp only [g, h4, h2, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 8 by decide, ↓reduceDIte, hlt, f, hge1, hge2]
      simpa [Nat.add_sub_cancel_left] using heq

end

end Octonionica.E8GolayMoonshine
