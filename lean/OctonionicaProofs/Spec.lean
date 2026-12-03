module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# OCTONIONICA Pure Mathematical Specification (`Spec.lean`)

Zero-Mathlib, pure-definition kernel specification for all six pillars of OCTONIONICA:
1. Fano-plane integer octonions `Oct` (`O(Z)`) & Cayley-Dickson sedenions `Sed` (`S(Z)`)
2. 7D cross product `Vec7`, 3-form `phi`, full 14D Lie algebra `g_2 = Der(O(Z))`, & integer `S^6` Nijenhuis expression `N_J`
3. 27D Albert algebra `Albert` (`J_3(O(Z))`), Freudenthal adjoint/determinant, & rank-1 Peirce projection
4. `2*E8` lattice basis & 240-vector minimal shell, Extended Binary Golay `[24,12,8]`, 24D Conway Leech lattice `sqrt(8)*Lambda_24`, & Ramanujan `tau` (Eisenstein & Euler product)
5. Golden ring `Golden` (`Z[phi]`), cyclotomic ring `Cyc10` (`Z[zeta_10]`), Fibonacci anyon `F`, `R`, 3x3 pentagon, braid `B_3`
6. Markov cubic equation `x^2 + y^2 + z^2 = 3xyz`, Vieta involution, Fibonacci & Pell branches
-/

namespace Octonionica.Spec

@[expose] public section

-- ============================================================================
-- 0. BASIC INTEGER HELPERS
-- ============================================================================

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Int.mul_nonneg h2 h2

-- ============================================================================
-- 1. PILLAR I: FANO-PLANE OCTONIONS O(Z) & CAYLEY-DICKSON SEDENIONS S(Z)
--    Fano oriented triples: (1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3)
-- ============================================================================

structure Oct where
  e0 : Int
  e1 : Int
  e2 : Int
  e3 : Int
  e4 : Int
  e5 : Int
  e6 : Int
  e7 : Int
  deriving DecidableEq, Repr

namespace Oct

def zero : Oct := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one  : Oct := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

def basis : Nat → Oct
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
  | _ => zero

def add (x y : Oct) : Oct :=
  ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.e3 + y.e3,
   x.e4 + y.e4, x.e5 + y.e5, x.e6 + y.e6, x.e7 + y.e7⟩

def sub (x y : Oct) : Oct :=
  ⟨x.e0 - y.e0, x.e1 - y.e1, x.e2 - y.e2, x.e3 - y.e3,
   x.e4 - y.e4, x.e5 - y.e5, x.e6 - y.e6, x.e7 - y.e7⟩

def neg (x : Oct) : Oct :=
  ⟨-x.e0, -x.e1, -x.e2, -x.e3, -x.e4, -x.e5, -x.e6, -x.e7⟩

def smul (c : Int) (x : Oct) : Oct :=
  ⟨c * x.e0, c * x.e1, c * x.e2, c * x.e3, c * x.e4, c * x.e5, c * x.e6, c * x.e7⟩

def conj (x : Oct) : Oct :=
  ⟨x.e0, -x.e1, -x.e2, -x.e3, -x.e4, -x.e5, -x.e6, -x.e7⟩

def normSq (x : Oct) : Int :=
  x.e0 * x.e0 + x.e1 * x.e1 + x.e2 * x.e2 + x.e3 * x.e3 +
  x.e4 * x.e4 + x.e5 * x.e5 + x.e6 * x.e6 + x.e7 * x.e7

/-- Exact Fano-plane Octonion multiplication (`e_a * e_b = +e_c` for cyclic `(a,b,c)` in
    `{(1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3)}`). -/
def mul (x y : Oct) : Oct :=
  { e0 := x.e0*y.e0 - x.e1*y.e1 - x.e2*y.e2 - x.e3*y.e3 - x.e4*y.e4 - x.e5*y.e5 - x.e6*y.e6 - x.e7*y.e7
    e1 := x.e0*y.e1 + x.e1*y.e0 + x.e2*y.e4 - x.e4*y.e2 + x.e5*y.e6 - x.e6*y.e5 + x.e3*y.e7 - x.e7*y.e3
    e2 := x.e0*y.e2 + x.e2*y.e0 + x.e3*y.e5 - x.e5*y.e3 + x.e6*y.e7 - x.e7*y.e6 + x.e4*y.e1 - x.e1*y.e4
    e3 := x.e0*y.e3 + x.e3*y.e0 + x.e4*y.e6 - x.e6*y.e4 + x.e7*y.e1 - x.e1*y.e7 + x.e5*y.e2 - x.e2*y.e5
    e4 := x.e0*y.e4 + x.e4*y.e0 + x.e5*y.e7 - x.e7*y.e5 + x.e1*y.e2 - x.e2*y.e1 + x.e6*y.e3 - x.e3*y.e6
    e5 := x.e0*y.e5 + x.e5*y.e0 + x.e6*y.e1 - x.e1*y.e6 + x.e2*y.e3 - x.e3*y.e2 + x.e7*y.e4 - x.e4*y.e7
    e6 := x.e0*y.e6 + x.e6*y.e0 + x.e7*y.e2 - x.e2*y.e7 + x.e3*y.e4 - x.e4*y.e3 + x.e1*y.e5 - x.e5*y.e1
    e7 := x.e0*y.e7 + x.e7*y.e0 + x.e1*y.e3 - x.e3*y.e1 + x.e4*y.e5 - x.e5*y.e4 + x.e2*y.e6 - x.e6*y.e2 }

def assoc (x y z : Oct) : Oct := sub (mul (mul x y) z) (mul x (mul y z))

end Oct

/-- 16-dimensional Cayley-Dickson Sedenions `S(Z) = O(Z) + O(Z) l`. -/
structure Sed where
  lo : Oct
  hi : Oct
  deriving DecidableEq, Repr

namespace Sed

def zero : Sed := ⟨Oct.zero, Oct.zero⟩
def add (u v : Sed) : Sed := ⟨Oct.add u.lo v.lo, Oct.add u.hi v.hi⟩
def smul (c : Int) (u : Sed) : Sed := ⟨Oct.smul c u.lo, Oct.smul c u.hi⟩
def normSq (u : Sed) : Int := Oct.normSq u.lo + Oct.normSq u.hi

/-- Exact Cayley-Dickson doubling product: `(a, b) * (c, d) = (a*c - conj(d)*b, d*a + b*conj(c))`. -/
def mul (u v : Sed) : Sed :=
  ⟨Oct.sub (Oct.mul u.lo v.lo) (Oct.mul (Oct.conj v.hi) u.hi),
   Oct.add (Oct.mul v.hi u.lo) (Oct.mul u.hi (Oct.conj v.lo))⟩

/-- Four explicit `Z`-basis vectors spanning the 4D right annihilator `ker(L_{e1 + e10}) ⊂ S(Z)`. -/
def annBasis (k : Fin 4) : Sed :=
  match k.val with
  | 0 => ⟨Oct.neg (Oct.basis 6), Oct.basis 3⟩
  | 1 => ⟨Oct.basis 7, Oct.basis 5⟩
  | 2 => ⟨Oct.basis 3, Oct.basis 6⟩
  | _ => ⟨Oct.neg (Oct.basis 5), Oct.basis 7⟩

def annLinComb (c : Fin 4 → Int) : Sed :=
  add (add (smul (c ⟨0, by decide⟩) (annBasis ⟨0, by decide⟩))
           (smul (c ⟨1, by decide⟩) (annBasis ⟨1, by decide⟩)))
      (add (smul (c ⟨2, by decide⟩) (annBasis ⟨2, by decide⟩))
           (smul (c ⟨3, by decide⟩) (annBasis ⟨3, by decide⟩)))

end Sed

-- ============================================================================
-- 2. PILLAR II: 7D CROSS PRODUCT, G2 3-FORM & S^6 NIJENHUIS TENSOR
-- ============================================================================

structure Vec7 where
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int
  v6 : Int
  v7 : Int
  deriving DecidableEq, Repr

namespace Vec7

def zero : Vec7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
def toOct (v : Vec7) : Oct := ⟨0, v.v1, v.v2, v.v3, v.v4, v.v5, v.v6, v.v7⟩
def ofOct (x : Oct) : Vec7 := ⟨x.e1, x.e2, x.e3, x.e4, x.e5, x.e6, x.e7⟩

def add (u v : Vec7) : Vec7 :=
  ⟨u.v1 + v.v1, u.v2 + v.v2, u.v3 + v.v3, u.v4 + v.v4, u.v5 + v.v5, u.v6 + v.v6, u.v7 + v.v7⟩

def sub (u v : Vec7) : Vec7 :=
  ⟨u.v1 - v.v1, u.v2 - v.v2, u.v3 - v.v3, u.v4 - v.v4, u.v5 - v.v5, u.v6 - v.v6, u.v7 - v.v7⟩

def neg (u : Vec7) : Vec7 := ⟨-u.v1, -u.v2, -u.v3, -u.v4, -u.v5, -u.v6, -u.v7⟩

def smul (c : Int) (u : Vec7) : Vec7 :=
  ⟨c * u.v1, c * u.v2, c * u.v3, c * u.v4, c * u.v5, c * u.v6, c * u.v7⟩

def dot (u v : Vec7) : Int :=
  u.v1 * v.v1 + u.v2 * v.v2 + u.v3 * v.v3 + u.v4 * v.v4 +
  u.v5 * v.v5 + u.v6 * v.v6 + u.v7 * v.v7

def normSq (u : Vec7) : Int := dot u u

/-- Exact 7D octonionic cross product `u x_7 v = Im(toOct u * toOct v)`. -/
def cross (u v : Vec7) : Vec7 := ofOct (Oct.mul (toOct u) (toOct v))

/-- Skew-symmetric 3-form `phi(u, v, w) = <u x_7 v, w>` on `Z^7`. -/
def phi3 (u v w : Vec7) : Int := dot (cross u v) w

/-- Exact `3×3` Gram determinant `det G(u, v, w) = ‖u ∧ v ∧ w‖²` of three vectors in `Z^7`. -/
def gramDet3 (u v w : Vec7) : Int :=
  let uu := normSq u
  let vv := normSq v
  let ww := normSq w
  let uv := dot u v
  let vw := dot v w
  let wu := dot w u
  uu * vv * ww + 2 * uv * vw * wu - uu * vw * vw - vv * wu * wu - ww * uv * uv

/-- Exact Jacobiator of `x_7`: `u x (v x w) + v x (w x u) + w x (u x v)`. -/
def jacobi (u v w : Vec7) : Vec7 :=
  add (cross u (cross v w)) (add (cross v (cross w u)) (cross w (cross u v)))

/-- Cleared-denominator integer model of `(nabla_A J) B` on `Z^7`:
    `(|p|^2) * (A x_7 B) - <A x_7 B, p> * p`. -/
def s6NablaJ (p A B : Vec7) : Vec7 :=
  let c := cross A B
  sub (smul (normSq p) c) (smul (dot c p) p)

/-- Cleared-denominator integer Nijenhuis expression `N_J(p; X, Y)` on `Z^7`. -/
def s6Nijenhuis (p X Y : Vec7) : Vec7 :=
  let jx := cross p X
  let jy := cross p Y
  add (sub (s6NablaJ p jx Y) (s6NablaJ p jy X))
      (cross p (sub (s6NablaJ p Y X) (s6NablaJ p X Y)))

end Vec7

/-- Explicit non-commuting derivations of `O(Z)`. -/
def g2DerivA (x : Oct) : Oct :=
  ⟨0, x.e6, x.e3, -x.e2, 0, 0, -x.e1, 0⟩

def g2DerivB (x : Oct) : Oct :=
  ⟨0, -x.e7, x.e5, 0, 0, -x.e2, 0, x.e1⟩

/-- General `Z`-linear endomorphism `L : O(Z) → O(Z)` specified by its 8 column images `L(e_0), ..., L(e_7)`. -/
structure LinOct where
  c0 : Oct
  c1 : Oct
  c2 : Oct
  c3 : Oct
  c4 : Oct
  c5 : Oct
  c6 : Oct
  c7 : Oct
  deriving DecidableEq, Repr

namespace LinOct

def zero : LinOct :=
  ⟨Oct.zero, Oct.zero, Oct.zero, Oct.zero, Oct.zero, Oct.zero, Oct.zero, Oct.zero⟩

def apply (L : LinOct) (x : Oct) : Oct :=
  Oct.add (Oct.add (Oct.add (Oct.smul x.e0 L.c0) (Oct.smul x.e1 L.c1))
                   (Oct.add (Oct.smul x.e2 L.c2) (Oct.smul x.e3 L.c3)))
          (Oct.add (Oct.add (Oct.smul x.e4 L.c4) (Oct.smul x.e5 L.c5))
                   (Oct.add (Oct.smul x.e6 L.c6) (Oct.smul x.e7 L.c7)))

def apply7 (L : LinOct) (v : Vec7) : Vec7 :=
  Vec7.ofOct (L.apply (Vec7.toOct v))

def add (A B : LinOct) : LinOct :=
  ⟨Oct.add A.c0 B.c0, Oct.add A.c1 B.c1, Oct.add A.c2 B.c2, Oct.add A.c3 B.c3,
   Oct.add A.c4 B.c4, Oct.add A.c5 B.c5, Oct.add A.c6 B.c6, Oct.add A.c7 B.c7⟩

def sub (A B : LinOct) : LinOct :=
  ⟨Oct.sub A.c0 B.c0, Oct.sub A.c1 B.c1, Oct.sub A.c2 B.c2, Oct.sub A.c3 B.c3,
   Oct.sub A.c4 B.c4, Oct.sub A.c5 B.c5, Oct.sub A.c6 B.c6, Oct.sub A.c7 B.c7⟩

def smul (k : Int) (A : LinOct) : LinOct :=
  ⟨Oct.smul k A.c0, Oct.smul k A.c1, Oct.smul k A.c2, Oct.smul k A.c3,
   Oct.smul k A.c4, Oct.smul k A.c5, Oct.smul k A.c6, Oct.smul k A.c7⟩

def comp (A B : LinOct) : LinOct :=
  ⟨A.apply B.c0, A.apply B.c1, A.apply B.c2, A.apply B.c3,
   A.apply B.c4, A.apply B.c5, A.apply B.c6, A.apply B.c7⟩

/-- Lie bracket `[A, B] = A ∘ B - B ∘ A` on `End_Z(O(Z))`. -/
def bracket (A B : LinOct) : LinOct :=
  sub (comp A B) (comp B A)

/-- Matrix trace `Tr(L) = ∑_{k=0}^7 L_{k,k}` of a `Z`-linear endomorphism of `O(Z)`. -/
def trace (L : LinOct) : Int :=
  L.c0.e0 + L.c1.e1 + L.c2.e2 + L.c3.e3 + L.c4.e4 + L.c5.e5 + L.c6.e6 + L.c7.e7

/-- Elementary skew-symmetric generator `E_{i,j}` mapping `e_i ↦ e_j` and `e_j ↦ -e_i`. -/
def skewPair (i j : Nat) : LinOct :=
  let col (k : Nat) : Oct :=
    if k == i then Oct.basis j else if k == j then Oct.neg (Oct.basis i) else Oct.zero
  ⟨col 0, col 1, col 2, col 3, col 4, col 5, col 6, col 7⟩

end LinOct

/-- Predicate asserting that `L ∈ End_Z(O(Z))` is an octonion derivation (`L(xy) = L(x)y + xL(y)`). -/
def IsOctDeriv (L : LinOct) : Prop :=
  ∀ x y : Oct, L.apply (Oct.mul x y) = Oct.add (Oct.mul (L.apply x) y) (Oct.mul x (L.apply y))

/-- Explicit 14-element unimodular `Z`-basis of `g_2(Z) = Der(O(Z))` corresponding to the 14 free
    skew-symmetric coordinates `(2,3), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5),
    (4,6), (4,7), (5,6), (5,7), (6,7)`. -/
def g2Basis (k : Fin 14) : LinOct :=
  match k.val with
  | 0  => LinOct.add (LinOct.skewPair 2 3) (LinOct.skewPair 1 6)
  | 1  => LinOct.sub (LinOct.skewPair 2 5) (LinOct.skewPair 1 7)
  | 2  => LinOct.sub (LinOct.skewPair 2 6) (LinOct.skewPair 1 3)
  | 3  => LinOct.add (LinOct.skewPair 2 7) (LinOct.skewPair 1 5)
  | 4  => LinOct.sub (LinOct.skewPair 3 4) (LinOct.skewPair 1 5)
  | 5  => LinOct.add (LinOct.skewPair 3 5) (LinOct.skewPair 1 4)
  | 6  => LinOct.add (LinOct.skewPair 3 6) (LinOct.skewPair 1 2)
  | 7  => LinOct.sub (LinOct.skewPair 3 7) (LinOct.skewPair 2 4)
  | 8  => LinOct.sub (LinOct.skewPair 4 5) (LinOct.skewPair 1 3)
  | 9  => LinOct.add (LinOct.skewPair 4 6) (LinOct.skewPair 1 7)
  | 10 => LinOct.sub (LinOct.skewPair 4 7) (LinOct.skewPair 1 6)
  | 11 => LinOct.sub (LinOct.skewPair 5 6) (LinOct.skewPair 2 4)
  | 12 => LinOct.sub (LinOct.skewPair 5 7) (LinOct.skewPair 1 2)
  | _  => LinOct.add (LinOct.skewPair 6 7) (LinOct.skewPair 1 4)

/-- Exact `Z`-linear combination `∑_{k=0}^{13} c_k * g2Basis k`. -/
def g2LinComb (c : Fin 14 → Int) : LinOct :=
  LinOct.add
    (LinOct.add
      (LinOct.add (LinOct.add (LinOct.smul (c ⟨0, by decide⟩) (g2Basis ⟨0, by decide⟩))
                              (LinOct.smul (c ⟨1, by decide⟩) (g2Basis ⟨1, by decide⟩)))
                  (LinOct.add (LinOct.smul (c ⟨2, by decide⟩) (g2Basis ⟨2, by decide⟩))
                              (LinOct.smul (c ⟨3, by decide⟩) (g2Basis ⟨3, by decide⟩))))
      (LinOct.add (LinOct.add (LinOct.smul (c ⟨4, by decide⟩) (g2Basis ⟨4, by decide⟩))
                              (LinOct.smul (c ⟨5, by decide⟩) (g2Basis ⟨5, by decide⟩)))
                  (LinOct.smul (c ⟨6, by decide⟩) (g2Basis ⟨6, by decide⟩))))
    (LinOct.add
      (LinOct.add (LinOct.add (LinOct.smul (c ⟨7, by decide⟩) (g2Basis ⟨7, by decide⟩))
                              (LinOct.smul (c ⟨8, by decide⟩) (g2Basis ⟨8, by decide⟩)))
                  (LinOct.add (LinOct.smul (c ⟨9, by decide⟩) (g2Basis ⟨9, by decide⟩))
                              (LinOct.smul (c ⟨10, by decide⟩) (g2Basis ⟨10, by decide⟩))))
      (LinOct.add (LinOct.add (LinOct.smul (c ⟨11, by decide⟩) (g2Basis ⟨11, by decide⟩))
                              (LinOct.smul (c ⟨12, by decide⟩) (g2Basis ⟨12, by decide⟩)))
                  (LinOct.smul (c ⟨13, by decide⟩) (g2Basis ⟨13, by decide⟩))))

-- ============================================================================
-- 3. PILLAR III: 27D EXCEPTIONAL ALBERT JORDAN ALGEBRA J_3(O)
-- ============================================================================

structure Albert where
  a1 : Int
  a2 : Int
  a3 : Int
  u1 : Oct
  u2 : Oct
  u3 : Oct
  deriving DecidableEq, Repr

namespace Albert

def zero : Albert := ⟨0, 0, 0, Oct.zero, Oct.zero, Oct.zero⟩
def id   : Albert := ⟨1, 1, 1, Oct.zero, Oct.zero, Oct.zero⟩

def add (X Y : Albert) : Albert :=
  ⟨X.a1 + Y.a1, X.a2 + Y.a2, X.a3 + Y.a3,
   Oct.add X.u1 Y.u1, Oct.add X.u2 Y.u2, Oct.add X.u3 Y.u3⟩

def sub (X Y : Albert) : Albert :=
  ⟨X.a1 - Y.a1, X.a2 - Y.a2, X.a3 - Y.a3,
   Oct.sub X.u1 Y.u1, Oct.sub X.u2 Y.u2, Oct.sub X.u3 Y.u3⟩

def smul (c : Int) (X : Albert) : Albert :=
  ⟨c * X.a1, c * X.a2, c * X.a3,
   Oct.smul c X.u1, Oct.smul c X.u2, Oct.smul c X.u3⟩

/-- Cyclic `C_3` automorphism of `J_3(O(Z))`. -/
def cyc (X : Albert) : Albert :=
  ⟨X.a2, X.a3, X.a1, X.u2, X.u3, X.u1⟩

/-- Standard diagonal matrix unit `E_1` and off-diagonal Peirce entry `F_1(w)`. -/
def e1 : Albert := ⟨1, 0, 0, Oct.zero, Oct.zero, Oct.zero⟩
def f1 (w : Oct) : Albert := ⟨0, 0, 0, w, Oct.zero, Oct.zero⟩

/-- Cleared-denominator Jordan product `2 * (X o Y) = X Y + Y X` in `J_3(O)`. -/
def mul2 (X Y : Albert) : Albert :=
  let c1 := 2 * X.a1 * Y.a1 + 2 * (Oct.mul X.u3 (Oct.conj Y.u3)).e0 + 2 * (Oct.mul (Oct.conj X.u2) Y.u2).e0
  let c2 := 2 * X.a2 * Y.a2 + 2 * (Oct.mul (Oct.conj X.u3) Y.u3).e0 + 2 * (Oct.mul X.u1 (Oct.conj Y.u1)).e0
  let c3 := 2 * X.a3 * Y.a3 + 2 * (Oct.mul X.u2 (Oct.conj Y.u2)).e0 + 2 * (Oct.mul (Oct.conj X.u1) Y.u1).e0
  let w1 := Oct.add (Oct.add (Oct.smul (X.a2 + X.a3) Y.u1) (Oct.smul (Y.a2 + Y.a3) X.u1))
                    (Oct.add (Oct.mul (Oct.conj X.u3) (Oct.conj Y.u2)) (Oct.mul (Oct.conj Y.u3) (Oct.conj X.u2)))
  let w2 := Oct.add (Oct.add (Oct.smul (X.a3 + X.a1) Y.u2) (Oct.smul (Y.a3 + Y.a1) X.u2))
                    (Oct.add (Oct.mul (Oct.conj X.u1) (Oct.conj Y.u3)) (Oct.mul (Oct.conj Y.u1) (Oct.conj X.u3)))
  let w3 := Oct.add (Oct.add (Oct.smul (X.a1 + X.a2) Y.u3) (Oct.smul (Y.a1 + Y.a2) X.u3))
                    (Oct.add (Oct.mul (Oct.conj X.u2) (Oct.conj Y.u1)) (Oct.mul (Oct.conj Y.u2) (Oct.conj X.u1)))
  ⟨c1, c2, c3, w1, w2, w3⟩

def trace (X : Albert) : Int := X.a1 + X.a2 + X.a3

def quadFormS (X : Albert) : Int :=
  X.a1 * X.a2 + X.a2 * X.a3 + X.a3 * X.a1 -
  Oct.normSq X.u1 - Oct.normSq X.u2 - Oct.normSq X.u3

/-- Exact Freudenthal cubic determinant `det(X)` over non-associative `O(Z)`. -/
def det (X : Albert) : Int :=
  X.a1 * X.a2 * X.a3 + 2 * (Oct.mul (Oct.mul X.u1 X.u2) X.u3).e0 -
  X.a1 * Oct.normSq X.u1 - X.a2 * Oct.normSq X.u2 - X.a3 * Oct.normSq X.u3

/-- Exact Freudenthal quadratic adjoint `X#` in `J_3(O)`. -/
def adjoint (X : Albert) : Albert :=
  ⟨X.a2 * X.a3 - Oct.normSq X.u1,
   X.a3 * X.a1 - Oct.normSq X.u2,
   X.a1 * X.a2 - Oct.normSq X.u3,
   Oct.sub (Oct.mul (Oct.conj X.u3) (Oct.conj X.u2)) (Oct.smul X.a1 X.u1),
   Oct.sub (Oct.mul (Oct.conj X.u1) (Oct.conj X.u3)) (Oct.smul X.a2 X.u2),
   Oct.sub (Oct.mul (Oct.conj X.u2) (Oct.conj X.u1)) (Oct.smul X.a3 X.u3)⟩

end Albert

-- ============================================================================
-- 4. PILLAR IV: E8 LATTICE, EXTENDED GOLAY [24,12,8], LEECH ARITHMETIC & RAMANUJAN TAU
-- ============================================================================

/-- Standard Euclidean dot product on `Z^8` (represented as `Oct`). -/
def Oct.dot (x y : Oct) : Int :=
  x.e0 * y.e0 + x.e1 * y.e1 + x.e2 * y.e2 + x.e3 * y.e3 +
  x.e4 * y.e4 + x.e5 * y.e5 + x.e6 * y.e6 + x.e7 * y.e7

/-- Membership predicate for the scaled even lattice `2 * E8 ⊂ Z^8`:
    all 8 coordinates share the same parity (`mod 2`) and their sum is divisible by 4. -/
def IsInTwoE8 (x : Oct) : Prop :=
  (x.e0 % 2 = x.e1 % 2 ∧ x.e0 % 2 = x.e2 % 2 ∧ x.e0 % 2 = x.e3 % 2 ∧
   x.e0 % 2 = x.e4 % 2 ∧ x.e0 % 2 = x.e5 % 2 ∧ x.e0 % 2 = x.e6 % 2 ∧
   x.e0 % 2 = x.e7 % 2) ∧
  (x.e0 + x.e1 + x.e2 + x.e3 + x.e4 + x.e5 + x.e6 + x.e7) % 4 = 0

/-- Exact decidable boolean predicate matching `IsInTwoE8`. -/
def isInTwoE8B (x : Oct) : Bool :=
  let p := x.e0 % 2
  (p == x.e1 % 2) && (p == x.e2 % 2) && (p == x.e3 % 2) &&
  (p == x.e4 % 2) && (p == x.e5 % 2) && (p == x.e6 % 2) &&
  (p == x.e7 % 2) &&
  ((x.e0 + x.e1 + x.e2 + x.e3 + x.e4 + x.e5 + x.e6 + x.e7) % 4 == 0)

/-- Exact 8×8 Bourbaki Cartan/Gram matrix of `E8`. -/
def e8Cartan : List (List Int) :=
  [[ 2,-1, 0, 0, 0, 0, 0, 0],
   [-1, 2,-1, 0, 0, 0, 0, 0],
   [ 0,-1, 2,-1, 0, 0, 0,-1],
   [ 0, 0,-1, 2,-1, 0, 0, 0],
   [ 0, 0, 0,-1, 2,-1, 0, 0],
   [ 0, 0, 0, 0,-1, 2,-1, 0],
   [ 0, 0, 0, 0, 0,-1, 2, 0],
   [ 0, 0,-1, 0, 0, 0, 0, 2]]

/-- Explicit 8-vector simple root basis of `2 * E8` whose Gram matrix equals `4 * e8Cartan`. -/
def twoE8Basis : List Oct :=
  [ ⟨ 1,-1,-1,-1,-1,-1,-1, 1⟩,
    ⟨-2, 2, 0, 0, 0, 0, 0, 0⟩,
    ⟨ 0,-2, 2, 0, 0, 0, 0, 0⟩,
    ⟨ 0, 0,-2, 2, 0, 0, 0, 0⟩,
    ⟨ 0, 0, 0,-2, 2, 0, 0, 0⟩,
    ⟨ 0, 0, 0, 0,-2, 2, 0, 0⟩,
    ⟨ 0, 0, 0, 0, 0,-2, 2, 0⟩,
    ⟨ 2, 2, 0, 0, 0, 0, 0, 0⟩ ]

def twoE8BasisGram : List (List Int) :=
  twoE8Basis.map fun u => twoE8Basis.map fun v => Oct.dot u v

/-- Exact `Z`-linear combination `∑_{i=0}^{7} c_i • twoE8Basis[i]`. -/
def twoE8Comb (c0 c1 c2 c3 c4 c5 c6 c7 : Int) : Oct :=
  ⟨c0 - 2 * c1 + 2 * c7,
   -c0 + 2 * c1 - 2 * c2 + 2 * c7,
   -c0 + 2 * c2 - 2 * c3,
   -c0 + 2 * c3 - 2 * c4,
   -c0 + 2 * c4 - 2 * c5,
   -c0 + 2 * c5 - 2 * c6,
   -c0 + 2 * c6,
   c0⟩

def e8CartanScaled4 : List (List Int) :=
  e8Cartan.map fun row => row.map fun c => 4 * c

/-- Structural helper for exact integer matrix determinant via cofactor expansion along the first row. -/
def matDetRow (detSub : List (List Int) → Int) (rest : List (List Int)) :
    Nat → List Int → Int → Int → Int
  | _, [], _, acc => acc
  | col, a :: tl, sgn, acc =>
    let acc' :=
      if a == 0 then acc
      else
        let minor := rest.map (fun r => r.take col ++ r.drop (col + 1))
        acc + sgn * a * detSub minor
    matDetRow detSub rest (col + 1) tl (-sgn) acc'

/-- Exact integer determinant for small square matrices (`List (List Int)`), structurally recursive for kernel `decide`. -/
def matDetInt : Nat → List (List Int) → Int
  | 0, _ => 1
  | 1, [[a]] => a
  | n + 1, rows =>
    match rows with
    | [] => 1
    | r0 :: rest => matDetRow (matDetInt n) rest 0 r0 1 0

/-- Construct an `Oct` from an 8-coordinate integer list (0-padded if shorter). -/
def octOfList : List Int → Oct
  | [a0, a1, a2, a3, a4, a5, a6, a7] => ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  | _ => Oct.zero

/-- Exact lexicographic enumerator of all `k`-tuples over `{-2, 0, 2}` containing exactly `rem` nonzero (`±2`) entries. -/
def enumEvenTuples : Nat → Nat → List (List Int)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, 0 => (enumEvenTuples k 0).map (fun t => 0 :: t)
  | k + 1, r + 1 =>
      (enumEvenTuples k r).map (fun t => (-2 : Int) :: t) ++
      (enumEvenTuples k (r + 1)).map (fun t => (0 : Int) :: t) ++
      (enumEvenTuples k r).map (fun t => (2 : Int) :: t)

/-- Exact lexicographic enumerator of all `k`-tuples over `{-1, 1}`. -/
def enumOddTuples : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 =>
      (enumOddTuples k).map (fun t => (-1 : Int) :: t) ++
      (enumOddTuples k).map (fun t => (1 : Int) :: t)

/-- Exact 112 integer-type minimal vectors `±2 e_i ± 2 e_j` of `2 * E8` (normSq = 8). -/
def twoE8EvenShell : List Oct :=
  (enumEvenTuples 8 2).map octOfList

/-- Exact 128 spinor-type minimal vectors `(±1)^8` of `2 * E8` with `sum % 4 = 0` (normSq = 8). -/
def twoE8OddShell : List Oct :=
  ((enumOddTuples 8).map octOfList).filter isInTwoE8B

/-- Complete minimal shell `{x ∈ 2*E8 : normSq x = 8}` (240 pairwise distinct vectors). -/
def twoE8MinimalShell : List Oct :=
  twoE8EvenShell ++ twoE8OddShell

/-- Closed-form binomial/parity counts `4*C(8,2) = 112` and `2^7 = 128` (retained for backward compatibility;
    see `two_e8_minimal_shell_exact_240` for the full lattice enumeration against `IsInTwoE8` and `Oct.normSq`). -/
def e8EvenRootCount : Nat :=
  let pairs := (List.range 8).foldl (fun acc i =>
    acc + ((List.range 8).filter (fun j => i < j)).length) 0
  pairs * 4

def e8SpinorCountRec : Nat → Nat → Nat
  | 0, parity => if parity % 2 == 0 then 1 else 0
  | k + 1, parity => e8SpinorCountRec k parity + e8SpinorCountRec k (parity + 1)

def e8SpinorRootCount : Nat := e8SpinorCountRec 8 0

/-- Exact 12 generator rows (packed 24-bit `UInt32`) of the Extended Binary Golay Code `G_24 = [I_12 | B]`. -/
def golayRows : List Nat :=
  let nqr0 : List Nat := [0, 2, 6, 7, 8, 10]
  let row0 : Nat := 1 ||| ((List.range 11).foldl (fun acc j => acc ||| (1 <<< (13 + j))) 0)
  let otherRows := (List.range 11).map (fun i =>
    let leftBit := 1 <<< (i + 1)
    let borderBit := 1 <<< 12
    let cyc := (List.range 11).foldl (fun acc j =>
      let d := (j + 11 - i) % 11
      if nqr0.contains d then acc ||| (1 <<< (13 + j)) else acc) 0
    leftBit ||| borderBit ||| cyc)
  row0 :: otherRows

def popcount24 (x : Nat) : Nat :=
  let rec go (k : Nat) (v : Nat) (acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (v >>> 1) (acc + (v &&& 1))
  go 24 x 0

/-- Single-pass exact weight spectrum `(w0, w8, w12, w16, w24, wOther)` across all `2^12 = 4096`
    linear combinations of the 12 generator rows of `G_24 = [I_12 | B]`. -/
def golayWeightSpectrumRec : List Nat → Nat → (Nat × Nat × Nat × Nat × Nat × Nat)
  | [], code =>
    match popcount24 code with
    | 0  => (1, 0, 0, 0, 0, 0)
    | 8  => (0, 1, 0, 0, 0, 0)
    | 12 => (0, 0, 1, 0, 0, 0)
    | 16 => (0, 0, 0, 1, 0, 0)
    | 24 => (0, 0, 0, 0, 1, 0)
    | _  => (0, 0, 0, 0, 0, 1)
  | r :: rs, code =>
    let (a0, a8, a12, a16, a24, aO) := golayWeightSpectrumRec rs code
    let (b0, b8, b12, b16, b24, bO) := golayWeightSpectrumRec rs (code ^^^ r)
    (a0 + b0, a8 + b8, a12 + b12, a16 + b16, a24 + b24, aO + bO)

def golayWeightSpectrum : (Nat × Nat × Nat × Nat × Nat × Nat) :=
  golayWeightSpectrumRec golayRows 0

/-- Exact divisor-power sum `sigma_k(n)` for `n ≥ 1`. -/
def sigmaPow (k n : Nat) : Int :=
  ((List.range n).filter (fun i => n % (i + 1) == 0)).foldl
    (fun (acc : Int) (i : Nat) => acc + (Int.ofNat (i + 1)) ^ k) 0

/-- Truncated formal power series multiplication up to degree `N - 1`. -/
def polyMulTrunc (N : Nat) (a b : List Int) : List Int :=
  (List.range N).map (fun k =>
    (List.range (k + 1)).foldl (fun acc i =>
      acc + a.getD i 0 * b.getD (k - i) 0) 0)

def e4Series (N : Nat) : List Int :=
  1 :: ((List.range (N - 1)).map (fun i => 240 * sigmaPow 3 (i + 1)))

def e6Series (N : Nat) : List Int :=
  1 :: ((List.range (N - 1)).map (fun i => -504 * sigmaPow 5 (i + 1)))

/-- Exact `1728 * Delta(q) = E_4(q)^3 - E_6(q)^2` up to degree `N - 1`. -/
def delta1728Series (N : Nat) : List Int :=
  let e4 := e4Series N
  let e6 := e6Series N
  let e4_3 := polyMulTrunc N (polyMulTrunc N e4 e4) e4
  let e6_2 := polyMulTrunc N e6 e6
  (List.range N).map (fun k => e4_3.getD k 0 - e6_2.getD k 0)

def ramanujanTauSeries (N : Nat) : List Int :=
  (delta1728Series N).map (fun c => c / 1728)

/-- Exact truncated Euler product `q * ∏_{m=1}^{N-1} (1 - q^m)^{24}` up to degree `N - 1`. -/
def polyMulOneMinusQPow (N m : Nat) (p : List Int) : List Int :=
  (List.range N).map (fun k => if k < m then p.getD k 0 else p.getD k 0 - p.getD (k - m) 0)

def iterNat {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | k + 1, f, x => iterNat k f (f x)

def ramanujanEulerSeries (N : Nat) : List Int :=
  let init : List Int := 1 :: List.replicate (N - 1) 0
  let prod := (List.range (N - 1)).foldl
    (fun acc i => iterNat 24 (polyMulOneMinusQPow N (i + 1)) acc) init
  0 :: prod.take (N - 1)

/-- Systematic encoder `F_2^{12} → F_2^{24}` for `G_24 = [I_12 | B]`. -/
def golayEncode (mask : Nat) : Nat :=
  let rec go (i : Nat) : List Nat → Nat → Nat
    | [], acc => acc
    | r :: rs, acc =>
      let acc' := if ((mask >>> i) &&& 1) == 1 then acc ^^^ r else acc
      go (i + 1) rs acc'
  go 0 golayRows 0

/-- Self-dual parity-check predicate for `G_24`: orthogonal mod 2 to all 12 rows of `golayRows`. -/
def golayParityCheck (c : Nat) : Bool :=
  golayRows.all fun r => popcount24 (c &&& r) % 2 == 0

/-- 24-dimensional integer vector for Conway's scaled Leech lattice `sqrt(8) * Lambda_24 ⊂ Z^24`. -/
abbrev Vec24 := Fin 24 → Int

def vec24Add (x y : Vec24) : Vec24 := fun i => x i + y i
def vec24Neg (x : Vec24) : Vec24 := fun i => -x i

def fin24Fold {α : Type} (f : α → Fin 24 → α) (init : α) : α :=
  let rec go (k : Nat) (hk : k ≤ 24) (acc : α) : α :=
    match k with
    | 0 => acc
    | n + 1 => go n (Nat.le_of_succ_le hk) (f acc ⟨n, Nat.lt_of_succ_le hk⟩)
  go 24 (Nat.le_refl 24) init

def vec24Sum (x : Vec24) : Int := fin24Fold (fun acc i => acc + x i) 0
def vec24NormSq (x : Vec24) : Int := fin24Fold (fun acc i => acc + x i * x i) 0

/-- Bitvector `c ∈ [0, 2^24)` recording `((x_i - m) / 2) mod 2` for Conway's Leech lattice construction. -/
def vec24Bits (m : Int) (x : Vec24) : Nat :=
  fin24Fold (fun acc i => if ((x i - m) / 2) % 2 == 1 then acc ||| (1 <<< i.val) else acc) 0

/-- **Conway's 24-Dimensional Scaled Leech Lattice `sqrt(8) * Lambda_24 ⊂ Z^24`:**
    `x ∈ sqrt(8) * Lambda_24` iff there exists `m ∈ {0, 1}` such that:
    (1) every coordinate satisfies `x_i ≡ m (mod 2)`,
    (2) `∑ x_i ≡ 4 * m (mod 8)`, and
    (3) the binary word `c_i = ((x_i - m) / 2) mod 2` lies in the Extended Binary Golay code `G_24`! -/
def IsInLeech24 (x : Vec24) : Prop :=
  ∃ m : Int, (m = 0 ∨ m = 1) ∧
    (∀ i : Fin 24, x i % 2 = m) ∧
    vec24Sum x % 8 = 4 * m ∧
    golayParityCheck (vec24Bits m x) = true

/-- Conway's three disjoint minimal-vector shapes (`normSq = 32`) in `sqrt(8) * Lambda_24`:
    - Shape `(±4)^2, 0^22`: 2 coordinates with `|x_i| = 4`, 22 zeros (`1,104` vectors)
    - Shape `(±2)^8, 0^16`: 8 coordinates with `|x_i| = 2` on a Golay octad, 16 zeros (`97,152` vectors)
    - Shape `(±3)^1, (±1)^23`: 1 coordinate with `|x_i| = 3`, 23 coordinates with `|x_i| = 1` (`98,304` vectors). -/
def vec24CountAbs (k : Int) (x : Vec24) : Nat :=
  fin24Fold (fun acc i => if x i == k || x i == -k then acc + 1 else acc) 0

def LeechShape42 (x : Vec24) : Prop :=
  (∀ i : Fin 24, x i = -4 ∨ x i = 0 ∨ x i = 4) ∧ vec24CountAbs 4 x = 2

def LeechShape28 (x : Vec24) : Prop :=
  (∀ i : Fin 24, x i = -2 ∨ x i = 0 ∨ x i = 2) ∧ vec24CountAbs 2 x = 8 ∧
  golayParityCheck (vec24Bits 0 x) = true ∧ popcount24 (vec24Bits 0 x) = 8

def LeechShape31 (x : Vec24) : Prop :=
  (∀ i : Fin 24, x i = -3 ∨ x i = -1 ∨ x i = 1 ∨ x i = 3) ∧ vec24CountAbs 3 x = 1

/-- Subtype of actual minimal vectors `{ x ∈ sqrt(8) * Lambda_24 : ‖x‖² = 32 }` in Conway's 24D Leech lattice. -/
abbrev LeechMinVec := { x : Vec24 // IsInLeech24 x ∧ vec24NormSq x = 32 }

-- ============================================================================
-- 5. PILLAR V: FIBONACCI ANYONS OVER EXACT Z[phi] & CYCLOTOMIC Z[zeta_10]
-- ============================================================================

/-- Exact Golden-Ratio ring `Z[phi]` where `phi^2 = phi + 1`, representing `a + b * phi`. -/
structure Golden where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Golden

def zero : Golden := ⟨0, 0⟩
def one  : Golden := ⟨1, 0⟩
def phi  : Golden := ⟨0, 1⟩
def phiInv : Golden := ⟨-1, 1⟩ -- phi - 1 = phi^-1

def add (x y : Golden) : Golden := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Golden) : Golden := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Golden) : Golden := ⟨-x.a, -x.b⟩
def mul (x y : Golden) : Golden := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Exact Galois conjugation `sigma(a + b * phi) = (a + b) - b * phi` sending `phi ↦ 1 - phi`. -/
def galoisConj (x : Golden) : Golden := ⟨x.a + x.b, -x.b⟩

end Golden

/-- Exact 10th cyclotomic integer ring `Z[zeta_10] = Z[z] / (z^4 - z^3 + z^2 - z + 1)`.
    Represents `c0 + c1 z + c2 z^2 + c3 z^3` where `z = exp(i pi / 5)`, `z^5 = -1`, `z^10 = 1`. -/
structure Cyc10 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Cyc10

def zero : Cyc10 := ⟨0, 0, 0, 0⟩
def one  : Cyc10 := ⟨1, 0, 0, 0⟩
def z    : Cyc10 := ⟨0, 1, 0, 0⟩

def add (x y : Cyc10) : Cyc10 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def sub (x y : Cyc10) : Cyc10 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩
def neg (x : Cyc10) : Cyc10 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Exact multiplication in `Z[zeta_10]` reduced modulo `z^4 = z^3 - z^2 + z - 1`. -/
def mul (x y : Cyc10) : Cyc10 :=
  let r0 := x.c0 * y.c0
  let r1 := x.c0 * y.c1 + x.c1 * y.c0
  let r2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let r3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let r4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let r5 := x.c2 * y.c3 + x.c3 * y.c2
  let r6 := x.c3 * y.c3
  -- Reduce r6 * z^6 = r6 * (z^5 - z^4 + z^3 - z^2)
  let s5 := r5 + r6
  let s4 := r4 - r6
  let s3 := r3 + r6
  let s2 := r2 - r6
  -- Reduce s5 * z^5 = s5 * (z^4 - z^3 + z^2 - z)
  let t4 := s4 + s5
  let t3 := s3 - s5
  let t2 := s2 + s5
  let t1 := r1 - s5
  -- Reduce t4 * z^4 = t4 * (z^3 - z^2 + z - 1)
  ⟨r0 - t4, t1 + t4, t2 - t4, t3 + t4⟩

def pow (x : Cyc10) : Nat → Cyc10
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Canonical embedding `Z[phi] ↪ Z[zeta_10]` via `phi = z + z^{-1} = 1 + z^2 - z^3`. -/
def ofGolden (g : Golden) : Cyc10 := ⟨g.a + g.b, 0, g.b, -g.b⟩

/-- Exact complex conjugation involution `z ↦ z^{-1} = z^9 = 1 - z + z^2 - z^3` on `Z[zeta_10]`. -/
def conj (x : Cyc10) : Cyc10 :=
  ⟨x.c0 + x.c1, -x.c1, x.c1 - x.c3, -x.c1 - x.c2⟩

end Cyc10

structure Mat2 (α : Type) where
  a00 : α
  a01 : α
  a10 : α
  a11 : α
  deriving DecidableEq, Repr

/-- Exact conjugate-transpose `A^* = (conj A)^T` of a `2×2` matrix over `Z[zeta_10]`. -/
def mat2DagCyc (A : Mat2 Cyc10) : Mat2 Cyc10 :=
  ⟨Cyc10.conj A.a00, Cyc10.conj A.a10, Cyc10.conj A.a01, Cyc10.conj A.a11⟩

/-- Exact Hermitian metric `H = diag(1, φ^{-1})` on `C^2` (positive-definite over `R`) in the algebraic gauge. -/
def fibMetricH : Mat2 Cyc10 :=
  ⟨Cyc10.one, Cyc10.zero, Cyc10.zero, Cyc10.ofGolden Golden.phiInv⟩

def mat2MulCyc (A B : Mat2 Cyc10) : Mat2 Cyc10 :=
  ⟨Cyc10.add (Cyc10.mul A.a00 B.a00) (Cyc10.mul A.a01 B.a10),
   Cyc10.add (Cyc10.mul A.a00 B.a01) (Cyc10.mul A.a01 B.a11),
   Cyc10.add (Cyc10.mul A.a10 B.a00) (Cyc10.mul A.a11 B.a10),
   Cyc10.add (Cyc10.mul A.a10 B.a01) (Cyc10.mul A.a11 B.a11)⟩

def mat2ScCyc (s : Cyc10) (A : Mat2 Cyc10) : Mat2 Cyc10 :=
  ⟨Cyc10.mul s A.a00, Cyc10.mul s A.a01, Cyc10.mul s A.a10, Cyc10.mul s A.a11⟩

def mat2IdCyc : Mat2 Cyc10 := ⟨Cyc10.one, Cyc10.zero, Cyc10.zero, Cyc10.one⟩

def mat2DetCyc (A : Mat2 Cyc10) : Cyc10 :=
  Cyc10.sub (Cyc10.mul A.a00 A.a11) (Cyc10.mul A.a01 A.a10)

def mat2TrCyc (A : Mat2 Cyc10) : Cyc10 := Cyc10.add A.a00 A.a11

def mat2PowCyc (A : Mat2 Cyc10) : Nat → Mat2 Cyc10
  | 0 => mat2IdCyc
  | n + 1 => mat2MulCyc (mat2PowCyc A n) A

/-- Exact gauge-rescaled Fibonacci anyon `F`-matrix in `Z[phi] ⊂ Z[zeta_10]` (satisfies `F^2 = I`). -/
def fibF : Mat2 Cyc10 :=
  let pi := Cyc10.ofGolden Golden.phiInv
  ⟨pi, pi, Cyc10.one, Cyc10.neg pi⟩

/-- Exact 3×3 matrix over `Cyc10` for the 3-dimensional fusion space `Hom(τ, τ^{⊗4})`. -/
structure Mat3 (α : Type) where
  r00 : α
  r01 : α
  r02 : α
  r10 : α
  r11 : α
  r12 : α
  r20 : α
  r21 : α
  r22 : α
  deriving DecidableEq, Repr

def mat3MulCyc (A B : Mat3 Cyc10) : Mat3 Cyc10 :=
  let d (a0 a1 a2 b0 b1 b2 : Cyc10) :=
    Cyc10.add (Cyc10.add (Cyc10.mul a0 b0) (Cyc10.mul a1 b1)) (Cyc10.mul a2 b2)
  ⟨d A.r00 A.r01 A.r02 B.r00 B.r10 B.r20,
   d A.r00 A.r01 A.r02 B.r01 B.r11 B.r21,
   d A.r00 A.r01 A.r02 B.r02 B.r12 B.r22,
   d A.r10 A.r11 A.r12 B.r00 B.r10 B.r20,
   d A.r10 A.r11 A.r12 B.r01 B.r11 B.r21,
   d A.r10 A.r11 A.r12 B.r02 B.r12 B.r22,
   d A.r20 A.r21 A.r22 B.r00 B.r10 B.r20,
   d A.r20 A.r21 A.r22 B.r01 B.r11 B.r21,
   d A.r20 A.r21 A.r22 B.r02 B.r12 B.r22⟩

/-- The five 3×3 Mac Lane pentagon associator steps on `Hom(τ, τ^{⊗4})` built directly from `fibF`. -/
def fibPentM1 (F : Mat2 Cyc10) : Mat3 Cyc10 :=
  ⟨Cyc10.one, Cyc10.zero, Cyc10.zero,
   Cyc10.zero, F.a00, F.a01,
   Cyc10.zero, F.a10, F.a11⟩

def fibPentM2 (F : Mat2 Cyc10) : Mat3 Cyc10 :=
  ⟨F.a00, Cyc10.zero, F.a01,
   Cyc10.zero, Cyc10.one, Cyc10.zero,
   F.a10, Cyc10.zero, F.a11⟩

def fibPentR3 (F : Mat2 Cyc10) : Mat3 Cyc10 :=
  ⟨Cyc10.zero, Cyc10.one, Cyc10.zero,
   F.a00, Cyc10.zero, F.a01,
   F.a10, Cyc10.zero, F.a11⟩

/-- Exact Fibonacci anyon braiding `R`-matrix: `diag(e^{-4pi i/5}, e^{3pi i/5}) = diag(z^6, z^3)`. -/
def fibR : Mat2 Cyc10 := ⟨Cyc10.pow Cyc10.z 6, Cyc10.zero, Cyc10.zero, Cyc10.pow Cyc10.z 3⟩
def fibRInv : Mat2 Cyc10 := ⟨Cyc10.pow Cyc10.z 4, Cyc10.zero, Cyc10.zero, Cyc10.pow Cyc10.z 7⟩

def fibSigma1 : Mat2 Cyc10 := fibR
def fibSigma2 : Mat2 Cyc10 := mat2MulCyc (mat2MulCyc fibF fibR) fibF
def fibSigma2Inv : Mat2 Cyc10 := mat2MulCyc (mat2MulCyc fibF fibRInv) fibF
def fibWordW : Mat2 Cyc10 := mat2MulCyc fibSigma1 fibSigma2Inv

/-- Exact Galois-conjugated trace recurrence for `W^k = (sigma_1 * sigma_2^{-1})^k` in `Z[phi]`:
    `sigma(Tr(W^0)) = 2`, `sigma(Tr(W^1)) = 1 + phi`, `sigma(Tr(W^{k+2})) = (1 + phi) * sigma(Tr(W^{k+1})) - sigma(Tr(W^k))`. -/
def fibConjTrace : Nat → Golden
  | 0 => ⟨2, 0⟩
  | 1 => ⟨1, 1⟩
  | k + 2 => Golden.sub (Golden.mul ⟨1, 1⟩ (fibConjTrace (k + 1))) (fibConjTrace k)

/-- Exact un-conjugated trace recurrence for `W^k` in `Z[phi]` (matches `Tr(W^k)`). -/
def fibTrace : Nat → Golden
  | 0 => ⟨2, 0⟩
  | 1 => ⟨2, -1⟩
  | k + 2 => Golden.sub (Golden.mul ⟨2, -1⟩ (fibTrace (k + 1))) (fibTrace k)

-- ============================================================================
-- 6. PILLAR VI: MARKOV CUBIC TREE, FIBONACCI/PELL BRANCHES & HURWITZ BARRIER
-- ============================================================================

def IsMarkov (x y z : Int) : Prop :=
  x * x + y * y + z * z = 3 * x * y * z

/-- Inductive Vieta-and-permutation reachability tree rooted at `(1, 1, 1)`. -/
inductive MarkovReach : Int → Int → Int → Prop where
  | root : MarkovReach 1 1 1
  | swap12 {x y z : Int} : MarkovReach x y z → MarkovReach y x z
  | swap23 {x y z : Int} : MarkovReach x y z → MarkovReach x z y
  | vieta {x y z : Int} : MarkovReach x y z → MarkovReach x y (3 * x * y - z)

/-- Binary quadratic form `Q(u, v) = a u^2 + b u v + c v^2` and its discriminant `b^2 - 4 a c`. -/
def binQuadForm (a b c u v : Int) : Int := a * u * u + b * u * v + c * v * v
def binQuadDisc (a b c : Int) : Int := b * b - 4 * a * c

def fibNat : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat (n + 1) + fibNat n

def pellNat : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellNat (n + 1) + pellNat n

end

end Octonionica.Spec
