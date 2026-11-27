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

end

end Octonionica.E8GolayMoonshine
