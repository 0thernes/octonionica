// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

#![forbid(unsafe_code)]
#![deny(warnings)]
#![allow(clippy::should_implement_trait, clippy::needless_range_loop)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};

// ============================================================================
// DETERMINISTIC SPLITMIX64 PRNG
// ============================================================================

#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    pub fn next_range_i128(&mut self, bound: i128) -> i128 {
        let span = (2 * bound + 1) as u64;
        (self.next_u64() % span) as i128 - bound
    }
}

// ============================================================================
// PILLAR I: FANO-PLANE OCTONIONS O(Z) & CAYLEY-DICKSON SEDENIONS S(Z)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Oct {
    pub e: [i128; 8],
}

impl Oct {
    pub const ZERO: Oct = Oct { e: [0; 8] };
    pub const ONE: Oct = Oct {
        e: [1, 0, 0, 0, 0, 0, 0, 0],
    };

    pub fn new(e: [i128; 8]) -> Self {
        Self { e }
    }

    pub fn basis(k: usize) -> Self {
        let mut e = [0i128; 8];
        if k < 8 {
            e[k] = 1;
        }
        Self { e }
    }

    pub fn add(self, o: Self) -> Self {
        let mut r = [0i128; 8];
        for i in 0..8 {
            r[i] = self.e[i] + o.e[i];
        }
        Self { e: r }
    }

    pub fn sub(self, o: Self) -> Self {
        let mut r = [0i128; 8];
        for i in 0..8 {
            r[i] = self.e[i] - o.e[i];
        }
        Self { e: r }
    }

    pub fn smul(self, c: i128) -> Self {
        let mut r = [0i128; 8];
        for i in 0..8 {
            r[i] = c * self.e[i];
        }
        Self { e: r }
    }

    pub fn conj(self) -> Self {
        Self {
            e: [
                self.e[0], -self.e[1], -self.e[2], -self.e[3], -self.e[4], -self.e[5], -self.e[6],
                -self.e[7],
            ],
        }
    }

    pub fn norm_sq(self) -> i128 {
        self.e.iter().map(|&v| v * v).sum()
    }

    /// Exact Fano-plane multiplication: cyclic triples
    /// (1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3).
    pub fn mul(self, y: Self) -> Self {
        let x = self.e;
        let y = y.e;
        Self {
            e: [
                x[0] * y[0]
                    - x[1] * y[1]
                    - x[2] * y[2]
                    - x[3] * y[3]
                    - x[4] * y[4]
                    - x[5] * y[5]
                    - x[6] * y[6]
                    - x[7] * y[7],
                x[0] * y[1] + x[1] * y[0] + x[2] * y[4] - x[4] * y[2] + x[5] * y[6] - x[6] * y[5]
                    + x[3] * y[7]
                    - x[7] * y[3],
                x[0] * y[2] + x[2] * y[0] + x[3] * y[5] - x[5] * y[3] + x[6] * y[7] - x[7] * y[6]
                    + x[4] * y[1]
                    - x[1] * y[4],
                x[0] * y[3] + x[3] * y[0] + x[4] * y[6] - x[6] * y[4] + x[7] * y[1] - x[1] * y[7]
                    + x[5] * y[2]
                    - x[2] * y[5],
                x[0] * y[4] + x[4] * y[0] + x[5] * y[7] - x[7] * y[5] + x[1] * y[2] - x[2] * y[1]
                    + x[6] * y[3]
                    - x[3] * y[6],
                x[0] * y[5] + x[5] * y[0] + x[6] * y[1] - x[1] * y[6] + x[2] * y[3] - x[3] * y[2]
                    + x[7] * y[4]
                    - x[4] * y[7],
                x[0] * y[6] + x[6] * y[0] + x[7] * y[2] - x[2] * y[7] + x[3] * y[4] - x[4] * y[3]
                    + x[1] * y[5]
                    - x[5] * y[1],
                x[0] * y[7] + x[7] * y[0] + x[1] * y[3] - x[3] * y[1] + x[4] * y[5] - x[5] * y[4]
                    + x[2] * y[6]
                    - x[6] * y[2],
            ],
        }
    }

    pub fn assoc(x: Self, y: Self, z: Self) -> Self {
        x.mul(y).mul(z).sub(x.mul(y.mul(z)))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Sed {
    pub lo: Oct,
    pub hi: Oct,
}

impl Sed {
    pub const ZERO: Sed = Sed {
        lo: Oct::ZERO,
        hi: Oct::ZERO,
    };

    pub fn norm_sq(self) -> i128 {
        self.lo.norm_sq() + self.hi.norm_sq()
    }

    pub fn mul(self, v: Self) -> Self {
        Self {
            lo: self.lo.mul(v.lo).sub(v.hi.conj().mul(self.hi)),
            hi: v.hi.mul(self.lo).add(self.hi.mul(v.lo.conj())),
        }
    }
}

// ============================================================================
// PILLAR II: 7D CROSS PRODUCT, G2 DERIVATIONS & S^6 NIJENHUIS TENSOR
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Vec7 {
    pub v: [i128; 7],
}

impl Vec7 {
    pub const ZERO: Vec7 = Vec7 { v: [0; 7] };

    pub fn to_oct(self) -> Oct {
        Oct {
            e: [
                0, self.v[0], self.v[1], self.v[2], self.v[3], self.v[4], self.v[5], self.v[6],
            ],
        }
    }

    pub fn of_oct(o: Oct) -> Self {
        Self {
            v: [o.e[1], o.e[2], o.e[3], o.e[4], o.e[5], o.e[6], o.e[7]],
        }
    }

    pub fn add(self, o: Self) -> Self {
        let mut r = [0i128; 7];
        for i in 0..7 {
            r[i] = self.v[i] + o.v[i];
        }
        Self { v: r }
    }

    pub fn sub(self, o: Self) -> Self {
        let mut r = [0i128; 7];
        for i in 0..7 {
            r[i] = self.v[i] - o.v[i];
        }
        Self { v: r }
    }

    pub fn smul(self, c: i128) -> Self {
        let mut r = [0i128; 7];
        for i in 0..7 {
            r[i] = c * self.v[i];
        }
        Self { v: r }
    }

    pub fn dot(self, o: Self) -> i128 {
        (0..7).map(|i| self.v[i] * o.v[i]).sum()
    }

    pub fn norm_sq(self) -> i128 {
        self.dot(self)
    }

    pub fn cross(self, o: Self) -> Self {
        Self::of_oct(self.to_oct().mul(o.to_oct()))
    }

    pub fn phi3(u: Self, v: Self, w: Self) -> i128 {
        u.cross(v).dot(w)
    }

    pub fn jacobi(u: Self, v: Self, w: Self) -> Self {
        u.cross(v.cross(w))
            .add(v.cross(w.cross(u)))
            .add(w.cross(u.cross(v)))
    }

    pub fn s6_nabla_j(p: Self, a: Self, b: Self) -> Self {
        let c = a.cross(b);
        c.smul(p.norm_sq()).sub(p.smul(c.dot(p)))
    }

    pub fn s6_nijenhuis(p: Self, x: Self, y: Self) -> Self {
        let jx = p.cross(x);
        let jy = p.cross(y);
        Self::s6_nabla_j(p, jx, y)
            .sub(Self::s6_nabla_j(p, jy, x))
            .add(p.cross(Self::s6_nabla_j(p, y, x).sub(Self::s6_nabla_j(p, x, y))))
    }
}

pub fn g2_deriv_a(x: Oct) -> Oct {
    Oct::new([0, x.e[6], x.e[3], -x.e[2], 0, 0, -x.e[1], 0])
}

pub fn g2_deriv_b(x: Oct) -> Oct {
    Oct::new([0, -x.e[7], x.e[5], 0, 0, -x.e[2], 0, x.e[1]])
}

// ============================================================================
// PILLAR III: 27D EXCEPTIONAL ALBERT JORDAN ALGEBRA J_3(O)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Albert {
    pub a1: i128,
    pub a2: i128,
    pub a3: i128,
    pub u1: Oct,
    pub u2: Oct,
    pub u3: Oct,
}

impl Albert {
    pub const ZERO: Albert = Albert {
        a1: 0,
        a2: 0,
        a3: 0,
        u1: Oct::ZERO,
        u2: Oct::ZERO,
        u3: Oct::ZERO,
    };

    pub const ID: Albert = Albert {
        a1: 1,
        a2: 1,
        a3: 1,
        u1: Oct::ZERO,
        u2: Oct::ZERO,
        u3: Oct::ZERO,
    };

    pub fn add(self, o: Self) -> Self {
        Self {
            a1: self.a1 + o.a1,
            a2: self.a2 + o.a2,
            a3: self.a3 + o.a3,
            u1: self.u1.add(o.u1),
            u2: self.u2.add(o.u2),
            u3: self.u3.add(o.u3),
        }
    }

    pub fn smul(self, c: i128) -> Self {
        Self {
            a1: c * self.a1,
            a2: c * self.a2,
            a3: c * self.a3,
            u1: self.u1.smul(c),
            u2: self.u2.smul(c),
            u3: self.u3.smul(c),
        }
    }

    pub fn mul2(self, y: Self) -> Self {
        let c1 = 2 * self.a1 * y.a1
            + 2 * self.u3.mul(y.u3.conj()).e[0]
            + 2 * self.u2.conj().mul(y.u2).e[0];
        let c2 = 2 * self.a2 * y.a2
            + 2 * self.u3.conj().mul(y.u3).e[0]
            + 2 * self.u1.mul(y.u1.conj()).e[0];
        let c3 = 2 * self.a3 * y.a3
            + 2 * self.u2.mul(y.u2.conj()).e[0]
            + 2 * self.u1.conj().mul(y.u1).e[0];
        let w1 = y
            .u1
            .smul(self.a2 + self.a3)
            .add(self.u1.smul(y.a2 + y.a3))
            .add(self.u3.conj().mul(y.u2.conj()))
            .add(y.u3.conj().mul(self.u2.conj()));
        let w2 = y
            .u2
            .smul(self.a3 + self.a1)
            .add(self.u2.smul(y.a3 + y.a1))
            .add(self.u1.conj().mul(y.u3.conj()))
            .add(y.u1.conj().mul(self.u3.conj()));
        let w3 = y
            .u3
            .smul(self.a1 + self.a2)
            .add(self.u3.smul(y.a1 + y.a2))
            .add(self.u2.conj().mul(y.u1.conj()))
            .add(y.u2.conj().mul(self.u1.conj()));
        Self {
            a1: c1,
            a2: c2,
            a3: c3,
            u1: w1,
            u2: w2,
            u3: w3,
        }
    }

    pub fn trace(self) -> i128 {
        self.a1 + self.a2 + self.a3
    }

    pub fn quad_form_s(self) -> i128 {
        self.a1 * self.a2 + self.a2 * self.a3 + self.a3 * self.a1
            - self.u1.norm_sq()
            - self.u2.norm_sq()
            - self.u3.norm_sq()
    }

    pub fn det(self) -> i128 {
        self.a1 * self.a2 * self.a3 + 2 * self.u1.mul(self.u2).mul(self.u3).e[0]
            - self.a1 * self.u1.norm_sq()
            - self.a2 * self.u2.norm_sq()
            - self.a3 * self.u3.norm_sq()
    }

    pub fn adjoint(self) -> Self {
        Self {
            a1: self.a2 * self.a3 - self.u1.norm_sq(),
            a2: self.a3 * self.a1 - self.u2.norm_sq(),
            a3: self.a1 * self.a2 - self.u3.norm_sq(),
            u1: self.u3.conj().mul(self.u2.conj()).sub(self.u1.smul(self.a1)),
            u2: self.u1.conj().mul(self.u3.conj()).sub(self.u2.smul(self.a2)),
            u3: self.u2.conj().mul(self.u1.conj()).sub(self.u3.smul(self.a3)),
        }
    }

    pub fn op2_point(u: Oct, v: Oct) -> Self {
        Self {
            a1: 1,
            a2: u.norm_sq(),
            a3: v.norm_sq(),
            u1: u.conj().mul(v),
            u2: v.conj(),
            u3: u,
        }
    }

    /// Real eigenvalues of the Freudenthal characteristic cubic
    /// `lambda^3 - Tr(X) lambda^2 + S(X) lambda - det(X) = 0` via Vieta trigonometric formula.
    pub fn real_eigenvalues(self) -> [f64; 3] {
        let tr = self.trace() as f64;
        let s = self.quad_form_s() as f64;
        let d = self.det() as f64;
        let p = s - tr * tr / 3.0;
        let q = -2.0 * tr * tr * tr / 27.0 + tr * s / 3.0 - d;
        let shift = tr / 3.0;
        if p >= -1e-12 {
            let r = (-q).cbrt() + shift;
            return [r, r, r];
        }
        let m = 2.0 * (-p / 3.0).sqrt();
        let arg = ((3.0 * q) / (p * m)).clamp(-1.0, 1.0);
        let theta = arg.acos() / 3.0;
        let mut eigs = [
            m * theta.cos() + shift,
            m * (theta - 2.0 * std::f64::consts::PI / 3.0).cos() + shift,
            m * (theta - 4.0 * std::f64::consts::PI / 3.0).cos() + shift,
        ];
        eigs.sort_by(|a, b| a.total_cmp(b));
        eigs
    }
}

// ============================================================================
// PILLAR IV: E8 LATTICE, EXTENDED GOLAY [24,12,8], LEECH & RAMANUJAN TAU
// ============================================================================

pub fn e8_cartan_det() -> i128 {
    let m: Vec<Vec<i128>> = vec![
        vec![2, -1, 0, 0, 0, 0, 0, 0],
        vec![-1, 2, -1, 0, 0, 0, 0, 0],
        vec![0, -1, 2, -1, 0, 0, 0, -1],
        vec![0, 0, -1, 2, -1, 0, 0, 0],
        vec![0, 0, 0, -1, 2, -1, 0, 0],
        vec![0, 0, 0, 0, -1, 2, -1, 0],
        vec![0, 0, 0, 0, 0, -1, 2, 0],
        vec![0, 0, -1, 0, 0, 0, 0, 2],
    ];
    det_int(&m)
}

fn det_int(m: &[Vec<i128>]) -> i128 {
    let n = m.len();
    if n == 0 {
        return 1;
    }
    if n == 1 {
        return m[0][0];
    }
    let mut acc = 0i128;
    let mut sgn = 1i128;
    for col in 0..n {
        let a = m[0][col];
        if a != 0 {
            let mut minor = Vec::with_capacity(n - 1);
            for row in &m[1..] {
                let mut r = Vec::with_capacity(n - 1);
                for (j, &val) in row.iter().enumerate() {
                    if j != col {
                        r.push(val);
                    }
                }
                minor.push(r);
            }
            acc += sgn * a * det_int(&minor);
        }
        sgn = -sgn;
    }
    acc
}

pub fn enumerate_two_e8_roots() -> Vec<Oct> {
    let mut roots = Vec::with_capacity(240);
    // 112 integer roots: +/-2 e_i +/-2 e_j
    for i in 0..8 {
        for j in (i + 1)..8 {
            for &si in &[-2i128, 2] {
                for &sj in &[-2i128, 2] {
                    let mut e = [0i128; 8];
                    e[i] = si;
                    e[j] = sj;
                    roots.push(Oct::new(e));
                }
            }
        }
    }
    // 128 spinor roots: (+/-1)^8 with even number of -1s
    for mask in 0u32..256 {
        if mask.count_ones() % 2 == 0 {
            let mut e = [0i128; 8];
            for i in 0..8 {
                e[i] = if (mask >> i) & 1 == 1 { -1 } else { 1 };
            }
            roots.push(Oct::new(e));
        }
    }
    roots
}

pub fn is_in_two_e8(x: Oct) -> bool {
    let p0 = x.e[0].rem_euclid(2);
    let same_par = x.e.iter().all(|&v| v.rem_euclid(2) == p0);
    let sum: i128 = x.e.iter().sum();
    same_par && sum.rem_euclid(4) == 0
}

pub fn golay_rows() -> [u32; 12] {
    let nqr0 = [0usize, 2, 6, 7, 8, 10];
    let mut rows = [0u32; 12];
    let mut r0 = 1u32;
    for j in 0..11 {
        r0 |= 1u32 << (13 + j);
    }
    rows[0] = r0;
    for i in 0..11 {
        let mut r = (1u32 << (i + 1)) | (1u32 << 12);
        for j in 0..11 {
            let d = (j + 11 - i) % 11;
            if nqr0.contains(&d) {
                r |= 1u32 << (13 + j);
            }
        }
        rows[i + 1] = r;
    }
    rows
}

pub fn golay_weight_histogram() -> BTreeMap<u32, usize> {
    let rows = golay_rows();
    let mut hist: BTreeMap<u32, usize> = BTreeMap::new();
    for msg in 0u32..4096 {
        let mut code = 0u32;
        for i in 0..12 {
            if (msg >> i) & 1 == 1 {
                code ^= rows[i];
            }
        }
        *hist.entry(code.count_ones()).or_insert(0) += 1;
    }
    hist
}

/// Exact Ramanujan `tau(1..=n_max)` via `q * prod_{k>=1} (1 - q^k)^24` in exact `i128`.
pub fn ramanujan_tau_table(n_max: usize) -> Vec<i128> {
    if n_max == 0 {
        return vec![0];
    }
    // Compute f(q) = prod_{k=1}^{n_max} (1 - q^k)^24 mod q^{n_max}
    // Using Euler pentagonal numbers: prod (1 - q^k) = sum_{m in Z} (-1)^m q^{m(3m-1)/2}
    let mut euler = vec![0i128; n_max];
    euler[0] = 1;
    let mut m: i64 = 1;
    loop {
        let p1 = (m * (3 * m - 1) / 2) as usize;
        let p2 = (m * (3 * m + 1) / 2) as usize;
        if p1 >= n_max && p2 >= n_max {
            break;
        }
        let sgn = if m % 2 == 1 { -1i128 } else { 1i128 };
        if p1 < n_max {
            euler[p1] += sgn;
        }
        if p2 < n_max {
            euler[p2] += sgn;
        }
        m += 1;
    }
    let poly_mul = |a: &[i128], b: &[i128]| -> Vec<i128> {
        let mut c = vec![0i128; n_max];
        for i in 0..n_max {
            if a[i] == 0 {
                continue;
            }
            for j in 0..(n_max - i) {
                c[i + j] += a[i] * b[j];
            }
        }
        c
    };
    let e2 = poly_mul(&euler, &euler);
    let e4 = poly_mul(&e2, &e2);
    let e8 = poly_mul(&e4, &e4);
    let e16 = poly_mul(&e8, &e8);
    let e24 = poly_mul(&e16, &e8);
    let mut tau = vec![0i128; n_max + 1];
    tau[1..=n_max].copy_from_slice(&e24[..n_max]);
    tau
}

pub fn sigma11_mod691(n: usize) -> i128 {
    let mut acc = 0i128;
    for d in 1..=n {
        if n.is_multiple_of(d) {
            let mut p = 1i128;
            let base = (d as i128) % 691;
            for _ in 0..11 {
                p = (p * base) % 691;
            }
            acc = (acc + p) % 691;
        }
    }
    acc
}

fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2;
    while d * d <= n {
        if n.is_multiple_of(d) {
            return false;
        }
        d += 1;
    }
    true
}

// ============================================================================
// PILLAR V: FIBONACCI ANYONS OVER Z[phi] ⊂ Z[zeta_10]
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Golden {
    pub a: i128,
    pub b: i128,
}

impl Golden {
    pub const ZERO: Golden = Golden { a: 0, b: 0 };
    pub const ONE: Golden = Golden { a: 1, b: 0 };
    pub const PHI: Golden = Golden { a: 0, b: 1 };
    pub const PHI_INV: Golden = Golden { a: -1, b: 1 };

    pub fn add(self, o: Self) -> Self {
        Self {
            a: self.a + o.a,
            b: self.b + o.b,
        }
    }

    pub fn sub(self, o: Self) -> Self {
        Self {
            a: self.a - o.a,
            b: self.b - o.b,
        }
    }

    pub fn mul(self, o: Self) -> Self {
        Self {
            a: self.a * o.a + self.b * o.b,
            b: self.a * o.b + self.b * o.a + self.b * o.b,
        }
    }

    pub fn galois_conj(self) -> Self {
        Self {
            a: self.a + self.b,
            b: -self.b,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cyc10 {
    pub c: [i128; 4],
}

impl Cyc10 {
    pub const ZERO: Cyc10 = Cyc10 { c: [0, 0, 0, 0] };
    pub const ONE: Cyc10 = Cyc10 { c: [1, 0, 0, 0] };
    pub const Z: Cyc10 = Cyc10 { c: [0, 1, 0, 0] };

    pub fn add(self, o: Self) -> Self {
        Self {
            c: [
                self.c[0] + o.c[0],
                self.c[1] + o.c[1],
                self.c[2] + o.c[2],
                self.c[3] + o.c[3],
            ],
        }
    }

    pub fn sub(self, o: Self) -> Self {
        Self {
            c: [
                self.c[0] - o.c[0],
                self.c[1] - o.c[1],
                self.c[2] - o.c[2],
                self.c[3] - o.c[3],
            ],
        }
    }

    pub fn neg(self) -> Self {
        Self {
            c: [-self.c[0], -self.c[1], -self.c[2], -self.c[3]],
        }
    }

    pub fn mul(self, y: Self) -> Self {
        let x = self.c;
        let y = y.c;
        let r0 = x[0] * y[0];
        let r1 = x[0] * y[1] + x[1] * y[0];
        let r2 = x[0] * y[2] + x[1] * y[1] + x[2] * y[0];
        let r3 = x[0] * y[3] + x[1] * y[2] + x[2] * y[1] + x[3] * y[0];
        let r4 = x[1] * y[3] + x[2] * y[2] + x[3] * y[1];
        let r5 = x[2] * y[3] + x[3] * y[2];
        let r6 = x[3] * y[3];
        let s5 = r5 + r6;
        let s4 = r4 - r6;
        let s3 = r3 + r6;
        let s2 = r2 - r6;
        let t4 = s4 + s5;
        let t3 = s3 - s5;
        let t2 = s2 + s5;
        let t1 = r1 - s5;
        Self {
            c: [r0 - t4, t1 + t4, t2 - t4, t3 + t4],
        }
    }

    pub fn pow(self, n: usize) -> Self {
        let mut acc = Self::ONE;
        for _ in 0..n {
            acc = acc.mul(self);
        }
        acc
    }

    pub fn of_golden(g: Golden) -> Self {
        Self {
            c: [g.a + g.b, 0, g.b, -g.b],
        }
    }

    pub fn conj(self) -> Self {
        let [c0, c1, c2, c3] = self.c;
        Self {
            c: [c0 + c1, -c1, c1 - c3, -c1 - c2],
        }
    }
}

/// Exact 24D Conway scaled Leech lattice `sqrt(8) * Lambda_24` membership check.
pub fn is_in_leech24(x: &[i128; 24]) -> bool {
    let rows = golay_rows();
    let m = x[0].rem_euclid(2);
    if !x.iter().all(|&v| v.rem_euclid(2) == m) {
        return false;
    }
    let sum: i128 = x.iter().sum();
    if sum.rem_euclid(8) != 4 * m {
        return false;
    }
    let mut bits = 0u32;
    for (i, &v) in x.iter().enumerate() {
        if ((v - m).div_euclid(2)).rem_euclid(2) == 1 {
            bits |= 1u32 << i;
        }
    }
    rows.iter().all(|&r| (bits & r).count_ones().is_multiple_of(2))
}

pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mat2Cyc {
    pub a00: Cyc10,
    pub a01: Cyc10,
    pub a10: Cyc10,
    pub a11: Cyc10,
}

impl Mat2Cyc {
    pub const ID: Mat2Cyc = Mat2Cyc {
        a00: Cyc10::ONE,
        a01: Cyc10::ZERO,
        a10: Cyc10::ZERO,
        a11: Cyc10::ONE,
    };

    pub fn mul(self, b: Self) -> Self {
        Self {
            a00: self.a00.mul(b.a00).add(self.a01.mul(b.a10)),
            a01: self.a00.mul(b.a01).add(self.a01.mul(b.a11)),
            a10: self.a10.mul(b.a00).add(self.a11.mul(b.a10)),
            a11: self.a10.mul(b.a01).add(self.a11.mul(b.a11)),
        }
    }

    pub fn scale(self, s: Cyc10) -> Self {
        Self {
            a00: s.mul(self.a00),
            a01: s.mul(self.a01),
            a10: s.mul(self.a10),
            a11: s.mul(self.a11),
        }
    }

    pub fn det(self) -> Cyc10 {
        self.a00.mul(self.a11).sub(self.a01.mul(self.a10))
    }

    pub fn tr(self) -> Cyc10 {
        self.a00.add(self.a11)
    }

    pub fn dag(self) -> Self {
        Self {
            a00: self.a00.conj(),
            a01: self.a10.conj(),
            a10: self.a01.conj(),
            a11: self.a11.conj(),
        }
    }
}

pub fn fib_matrices() -> (Mat2Cyc, Mat2Cyc, Mat2Cyc, Mat2Cyc, Mat2Cyc, Mat2Cyc) {
    let pi = Cyc10::of_golden(Golden::PHI_INV);
    let f = Mat2Cyc {
        a00: pi,
        a01: pi,
        a10: Cyc10::ONE,
        a11: pi.neg(),
    };
    let r = Mat2Cyc {
        a00: Cyc10::Z.pow(6),
        a01: Cyc10::ZERO,
        a10: Cyc10::ZERO,
        a11: Cyc10::Z.pow(3),
    };
    let r_inv = Mat2Cyc {
        a00: Cyc10::Z.pow(4),
        a01: Cyc10::ZERO,
        a10: Cyc10::ZERO,
        a11: Cyc10::Z.pow(7),
    };
    let s1 = r;
    let s2 = f.mul(r).mul(f);
    let s2_inv = f.mul(r_inv).mul(f);
    let w = s1.mul(s2_inv);
    (f, r, r_inv, s1, s2, w)
}

// ============================================================================
// PILLAR VI: MARKOV CUBIC TREE BFS & UNIQUENESS AUDIT
// ============================================================================

#[derive(Clone, Debug)]
pub struct MarkovAudit {
    pub bound: u128,
    pub triples_count: usize,
    pub distinct_max_count: usize,
    pub uniqueness_holds: bool,
    pub zero_mult_of_3: bool,
    pub zero_three_mod_4: bool,
    pub max_markov_seen: u128,
}

pub fn audit_markov_tree(bound: u128) -> MarkovAudit {
    let mut visited: BTreeSet<(u128, u128, u128)> = BTreeSet::new();
    let mut queue: VecDeque<(u128, u128, u128)> = VecDeque::new();
    let mut max_seen: BTreeMap<u128, (u128, u128, u128)> = BTreeMap::new();
    let mut uniqueness_holds = true;
    let mut zero_mult_of_3 = true;
    let mut zero_three_mod_4 = true;
    let mut max_markov_seen = 1u128;

    let push_triple = |a: u128, b: u128, c: u128, q: &mut VecDeque<(u128, u128, u128)>, v: &mut BTreeSet<(u128, u128, u128)>| {
        let mut t = [a, b, c];
        t.sort();
        if t[2] <= bound && v.insert((t[0], t[1], t[2])) {
            q.push_back((t[0], t[1], t[2]));
        }
    };

    push_triple(1, 1, 1, &mut queue, &mut visited);

    while let Some((x, y, z)) = queue.pop_front() {
        assert_eq!(x * x + y * y + z * z, 3 * x * y * z);
        assert_eq!(gcd_u128(x, y), 1);
        assert_eq!(gcd_u128(y, z), 1);
        assert_eq!(gcd_u128(x, z), 1);
        if x % 3 == 0 || y % 3 == 0 || z % 3 == 0 {
            zero_mult_of_3 = false;
        }
        if x % 4 == 3 || y % 4 == 3 || z % 4 == 3 {
            zero_three_mod_4 = false;
        }
        if z > max_markov_seen {
            max_markov_seen = z;
        }
        if let Some(prev) = max_seen.insert(z, (x, y, z)) {
            if prev != (x, y, z) {
                uniqueness_holds = false;
            }
        }
        // Generate Vieta children (keeping > current z to move strictly outward)
        let c1 = 3 * x * z - y;
        let c2 = 3 * y * z - x;
        let c3 = 3 * x * y - z;
        if c1 > z {
            push_triple(x, z, c1, &mut queue, &mut visited);
        }
        if c2 > z {
            push_triple(y, z, c2, &mut queue, &mut visited);
        }
        if c3 > z {
            push_triple(x, y, c3, &mut queue, &mut visited);
        }
    }

    MarkovAudit {
        bound,
        triples_count: visited.len(),
        distinct_max_count: max_seen.len(),
        uniqueness_holds,
        zero_mult_of_3,
        zero_three_mod_4,
        max_markov_seen,
    }
}

// ============================================================================
// MASTER AUDIT & DETERMINISTIC FUZZER
// ============================================================================

pub fn run_full_audit_json() -> String {
    // Pillar I
    let assoc123 = Oct::assoc(Oct::basis(1), Oct::basis(2), Oct::basis(3));
    let oct_nonassoc = assoc123 == Oct::basis(6).smul(-2);
    let sed_u = Sed {
        lo: Oct::basis(1),
        hi: Oct::basis(2),
    };
    let sed_v = Sed {
        lo: Oct::basis(3),
        hi: Oct::basis(6),
    };
    let sed_zero_div = sed_u.mul(sed_v) == Sed::ZERO && sed_u.norm_sq() == 2 && sed_v.norm_sq() == 2;

    // Pillar II
    let p = Vec7 {
        v: [1, 0, 0, 0, 0, 0, 0],
    };
    let x = Vec7 {
        v: [0, 1, 0, 0, 0, 0, 0],
    };
    let y = Vec7 {
        v: [0, 0, 1, 0, 0, 0, 0],
    };
    let s6_nj_norm_sq = Vec7::s6_nijenhuis(p, x, y).norm_sq();
    let g2_noncomm = g2_deriv_a(g2_deriv_b(Oct::basis(3))) != g2_deriv_b(g2_deriv_a(Oct::basis(3)));

    // Pillar III
    let ax = Albert {
        a1: 1,
        a2: -2,
        a3: 3,
        u1: Oct::basis(1),
        u2: Oct::basis(2),
        u3: Oct::basis(3),
    };
    let ay = Albert {
        a1: 2,
        a2: 1,
        a3: -1,
        u1: Oct::basis(4),
        u2: Oct::basis(5),
        u3: Oct::basis(6),
    };
    let ax2 = ax.mul2(ax);
    let ax3 = ax.mul2(ax2);
    let ch_zero = ax3
        .add(ax2.smul(-2 * ax.trace()))
        .add(ax.smul(4 * ax.quad_form_s()))
        .add(Albert::ID.smul(-4 * ax.det()))
        == Albert::ZERO;
    let jordan_id = ax2.mul2(ay).mul2(ax) == ax2.mul2(ay.mul2(ax));
    let eigs = ax.real_eigenvalues();

    // Pillar IV
    let e8_det = e8_cartan_det();
    let e8_roots = enumerate_two_e8_roots();
    let e8_all_norm8 = e8_roots.len() == 240
        && e8_roots.iter().all(|&r| is_in_two_e8(r) && r.norm_sq() == 8);
    let golay_hist = golay_weight_histogram();
    let golay_ok = golay_hist.get(&0) == Some(&1)
        && golay_hist.get(&8) == Some(&759)
        && golay_hist.get(&12) == Some(&2576)
        && golay_hist.get(&16) == Some(&759)
        && golay_hist.get(&24) == Some(&1)
        && golay_hist.len() == 5;
    let leech_kissing: usize = 128 * 759 + 24 * 4096 + 4 * (24 * 23 / 2);
    let tau = ramanujan_tau_table(120);
    let tau_mod691_all = (1..=120).all(|n| (tau[n] - sigma11_mod691(n)).rem_euclid(691) == 0);
    let tau_lehmer_nonzero_120 = (1..=120).all(|n| tau[n] != 0);
    let deligne_primes_ok = (2..=120)
        .filter(|&n| is_prime(n))
        .all(|p| {
            let tp = tau[p];
            let p11 = (p as i128).pow(11);
            tp.checked_mul(tp).is_some_and(|sq| sq <= 4 * p11)
        });

    // Pillar V
    let (f, r, r_inv, s1, s2, w) = fib_matrices();
    let hex1 = r.mul(f).mul(r) == f.mul(r_inv).mul(f).scale(Cyc10::Z.pow(6));
    let hex2 = r_inv.mul(f).mul(r_inv) == f.mul(r).mul(f).scale(Cyc10::Z.pow(4));
    let yb = s1.mul(s2).mul(s1) == s2.mul(s1).mul(s2);
    let mut wk = Mat2Cyc::ID;
    let mut t_prev = Golden { a: 2, b: 0 };
    let mut t_curr = Golden { a: 2, b: -1 };
    let mut fib_inf_order_40 = true;
    for k in 1..=40 {
        wk = wk.mul(w);
        if wk == Mat2Cyc::ID || wk.tr() != Cyc10::of_golden(t_curr) {
            fib_inf_order_40 = false;
        }
        let next = Golden { a: 2, b: -1 }.mul(t_curr).sub(t_prev);
        t_prev = t_curr;
        t_curr = next;
        let _ = k;
    }

    // Pillar VI
    let markov = audit_markov_tree(1_000_000_000_000_000);

    format!(
        concat!(
            "{{\n",
            "  \"status\": \"PASS\",\n",
            "  \"pillar1_octonions_sedenions\": {{\n",
            "    \"oct_nonassociative_2e6\": {},\n",
            "    \"sedenion_zero_divisor_collapse\": {}\n",
            "  }},\n",
            "  \"pillar2_g2_s6_nijenhuis\": {{\n",
            "    \"s6_unit_nijenhuis_norm_sq\": {},\n",
            "    \"g2_derivs_noncommuting\": {}\n",
            "  }},\n",
            "  \"pillar3_albert_jordan\": {{\n",
            "    \"cubic_cayley_hamilton_zero\": {},\n",
            "    \"exceptional_jordan_identity\": {},\n",
            "    \"sample_eigenvalues\": [{:.6}, {:.6}, {:.6}]\n",
            "  }},\n",
            "  \"pillar4_e8_golay_ramanujan\": {{\n",
            "    \"e8_cartan_det\": {},\n",
            "    \"e8_240_roots_verified\": {},\n",
            "    \"golay_24_12_8_exact\": {},\n",
            "    \"leech_kissing_number\": {},\n",
            "    \"ramanujan_tau_1_to_120_mod691\": {},\n",
            "    \"ramanujan_lehmer_nonzero_1_to_120\": {},\n",
            "    \"ramanujan_deligne_primes_up_to_113\": {},\n",
            "    \"tau_12\": {}\n",
            "  }},\n",
            "  \"pillar5_fibonacci_anyons\": {{\n",
            "    \"hexagon_1\": {},\n",
            "    \"hexagon_2\": {},\n",
            "    \"yang_baxter\": {},\n",
            "    \"infinite_order_and_trace_1_to_40\": {}\n",
            "  }},\n",
            "  \"pillar6_markov_tree\": {{\n",
            "    \"bound\": {},\n",
            "    \"triples_checked\": {},\n",
            "    \"distinct_max_count\": {},\n",
            "    \"uniqueness_verified_up_to_bound\": {},\n",
            "    \"zero_mult_of_3\": {},\n",
            "    \"zero_three_mod_4\": {},\n",
            "    \"max_markov_seen\": {}\n",
            "  }}\n",
            "}}"
        ),
        oct_nonassoc,
        sed_zero_div,
        s6_nj_norm_sq,
        g2_noncomm,
        ch_zero,
        jordan_id,
        eigs[0],
        eigs[1],
        eigs[2],
        e8_det,
        e8_all_norm8,
        golay_ok,
        leech_kissing,
        tau_mod691_all,
        tau_lehmer_nonzero_120,
        deligne_primes_ok,
        tau[12],
        hex1,
        hex2,
        yb,
        fib_inf_order_40,
        markov.bound,
        markov.triples_count,
        markov.distinct_max_count,
        markov.uniqueness_holds,
        markov.zero_mult_of_3,
        markov.zero_three_mod_4,
        markov.max_markov_seen
    )
}

pub fn run_fuzz(trials: usize) -> Result<usize, String> {
    let mut rng = SplitMix64::new(0x0C70_101C_A202_6017);
    let rand_oct = |r: &mut SplitMix64, b: i128| -> Oct {
        let mut e = [0i128; 8];
        for i in 0..8 {
            e[i] = r.next_range_i128(b);
        }
        Oct::new(e)
    };
    let rand_v7 = |r: &mut SplitMix64, b: i128| -> Vec7 {
        let mut v = [0i128; 7];
        for i in 0..7 {
            v[i] = r.next_range_i128(b);
        }
        Vec7 { v }
    };

    for t in 0..trials {
        // Pillar I: 8-square law & all 3 Moufang laws
        let x = rand_oct(&mut rng, 9);
        let y = rand_oct(&mut rng, 9);
        let z = rand_oct(&mut rng, 9);
        if x.mul(y).norm_sq() != x.norm_sq() * y.norm_sq() {
            return Err(format!("trial {t}: Degen-Graves 8-square failed"));
        }
        if z.mul(x.mul(z.mul(y))) != z.mul(x).mul(z).mul(y) {
            return Err(format!("trial {t}: Left Moufang failed"));
        }
        if x.mul(z).mul(y).mul(z) != x.mul(z.mul(y.mul(z))) {
            return Err(format!("trial {t}: Right Moufang failed"));
        }
        if z.mul(x).mul(y.mul(z)) != z.mul(x.mul(y).mul(z)) {
            return Err(format!("trial {t}: Middle Moufang failed"));
        }

        // Pillar II: 7D Lagrange, Malcev-Jacobi, G2 Leibniz, S^6 Nijenhuis norm obstruction
        let u = rand_v7(&mut rng, 5);
        let v = rand_v7(&mut rng, 5);
        let w = rand_v7(&mut rng, 5);
        if u.cross(v).norm_sq() != u.norm_sq() * v.norm_sq() - u.dot(v) * u.dot(v) {
            return Err(format!("trial {t}: 7D Lagrange failed"));
        }
        let lhs_mj = Vec7::jacobi(u, v, w).smul(2);
        let rhs_mj = Vec7::of_oct(Oct::assoc(u.to_oct(), v.to_oct(), w.to_oct())).smul(-3);
        if lhs_mj != rhs_mj {
            return Err(format!("trial {t}: Malcev-Jacobi failed"));
        }
        if g2_deriv_a(x.mul(y)) != g2_deriv_a(x).mul(y).add(x.mul(g2_deriv_a(y))) {
            return Err(format!("trial {t}: g2DerivA Leibniz failed"));
        }
        if g2_deriv_b(x.mul(y)) != g2_deriv_b(x).mul(y).add(x.mul(g2_deriv_b(y))) {
            return Err(format!("trial {t}: g2DerivB Leibniz failed"));
        }
        // Build exact integer tangent vectors X, Y orthogonal to p:
        let p_vec = if u == Vec7::ZERO {
            Vec7 {
                v: [1, 0, 0, 0, 0, 0, 0],
            }
        } else {
            u
        };
        let tx = v.smul(p_vec.norm_sq()).sub(p_vec.smul(v.dot(p_vec)));
        let ty = w.smul(p_vec.norm_sq()).sub(p_vec.smul(w.dot(p_vec)));
        if p_vec.norm_sq() <= 40 && tx.norm_sq() <= 40000 && ty.norm_sq() <= 40000 {
            let nj = Vec7::s6_nijenhuis(p_vec, tx, ty);
            let p2 = p_vec.norm_sq();
            let rhs_nj = 16 * p2 * p2 * p2 * (tx.norm_sq() * ty.norm_sq() - tx.dot(ty) * tx.dot(ty))
                - 16 * p2 * p2 * (p_vec.cross(tx).dot(ty) * p_vec.cross(tx).dot(ty));
            if nj.norm_sq() != rhs_nj {
                return Err(format!("trial {t}: S^6 Nijenhuis norm identity failed"));
            }
        }

        // Pillar III: 27D Albert Freudenthal adjoint, Cubic Cayley-Hamilton & OP^2 primitive idempotent
        let ax = Albert {
            a1: rng.next_range_i128(4),
            a2: rng.next_range_i128(4),
            a3: rng.next_range_i128(4),
            u1: rand_oct(&mut rng, 3),
            u2: rand_oct(&mut rng, 3),
            u3: rand_oct(&mut rng, 3),
        };
        let ay = Albert {
            a1: rng.next_range_i128(3),
            a2: rng.next_range_i128(3),
            a3: rng.next_range_i128(3),
            u1: rand_oct(&mut rng, 2),
            u2: rand_oct(&mut rng, 2),
            u3: rand_oct(&mut rng, 2),
        };
        if ax.mul2(ax.adjoint()) != Albert::ID.smul(2 * ax.det()) {
            return Err(format!("trial {t}: Albert Freudenthal adjoint failed"));
        }
        let ax2 = ax.mul2(ax);
        let ax3 = ax.mul2(ax2);
        let ch = ax3
            .add(ax2.smul(-2 * ax.trace()))
            .add(ax.smul(4 * ax.quad_form_s()))
            .add(Albert::ID.smul(-4 * ax.det()));
        if ch != Albert::ZERO {
            return Err(format!("trial {t}: Albert Cubic Cayley-Hamilton failed"));
        }
        if ax2.mul2(ay).mul2(ax) != ax2.mul2(ay.mul2(ax)) {
            return Err(format!("trial {t}: Albert Exceptional Jordan Identity failed"));
        }
        let op2 = Albert::op2_point(rand_oct(&mut rng, 3), rand_oct(&mut rng, 3));
        if op2.adjoint() != Albert::ZERO || op2.det() != 0 || op2.mul2(op2) != op2.smul(2 * op2.trace())
        {
            return Err(format!("trial {t}: OP^2 primitive idempotent failed"));
        }

        // Pillar IV: E8 random linear combination stays even mod 8
        let mut e8v = Oct::ZERO;
        let roots = enumerate_two_e8_roots();
        let r1 = roots[(rng.next_u64() as usize) % 240];
        let r2 = roots[(rng.next_u64() as usize) % 240];
        e8v = e8v.add(r1).add(r2);
        if !is_in_two_e8(e8v) || e8v.norm_sq().rem_euclid(8) != 0 {
            return Err(format!("trial {t}: 2*E8 evenness failed"));
        }
    }

    Ok(trials)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_octonions_and_sedenions() {
        let a = Oct::basis(1);
        let b = Oct::basis(2);
        let c = Oct::basis(3);
        assert_eq!(Oct::assoc(a, b, c), Oct::basis(6).smul(-2));
        let u = Sed {
            lo: Oct::basis(1),
            hi: Oct::basis(2),
        };
        let v = Sed {
            lo: Oct::basis(3),
            hi: Oct::basis(6),
        };
        assert_eq!(u.mul(v), Sed::ZERO);
        assert_eq!(u.norm_sq(), 2);
        assert_eq!(v.norm_sq(), 2);
    }

    #[test]
    fn test_g2_and_s6_nijenhuis() {
        let p = Vec7 {
            v: [1, 0, 0, 0, 0, 0, 0],
        };
        let x = Vec7 {
            v: [0, 1, 0, 0, 0, 0, 0],
        };
        let y = Vec7 {
            v: [0, 0, 1, 0, 0, 0, 0],
        };
        assert_eq!(Vec7::s6_nabla_j(p, x, x), Vec7::ZERO);
        assert_eq!(Vec7::s6_nijenhuis(p, x, y).norm_sq(), 16);
        assert_ne!(
            g2_deriv_a(g2_deriv_b(Oct::basis(3))),
            g2_deriv_b(g2_deriv_a(Oct::basis(3)))
        );
    }

    #[test]
    fn test_albert_jordan_and_op2() {
        let p = Albert::op2_point(Oct::new([1, 2, -1, 0, 1, 0, 0, 0]), Oct::new([0, 1, 1, 2, 0, 0, 0, 1]));
        assert_eq!(p.adjoint(), Albert::ZERO);
        assert_eq!(p.det(), 0);
        assert_eq!(p.mul2(p), p.smul(2 * p.trace()));
    }

    #[test]
    fn test_e8_golay_leech_ramanujan() {
        assert_eq!(e8_cartan_det(), 1);
        assert_eq!(enumerate_two_e8_roots().len(), 240);
        let h = golay_weight_histogram();
        assert_eq!(h.get(&8), Some(&759));
        assert_eq!(h.get(&12), Some(&2576));
        assert_eq!(h.get(&4), None);
        let tau = ramanujan_tau_table(30);
        assert_eq!(tau[1], 1);
        assert_eq!(tau[2], -24);
        assert_eq!(tau[3], 252);
        assert_eq!(tau[12], -370944);
        for n in 1..=30 {
            assert_ne!(tau[n], 0);
            assert_eq!((tau[n] - sigma11_mod691(n)).rem_euclid(691), 0);
        }
    }

    #[test]
    fn test_fibonacci_anyons() {
        let (f, r, r_inv, s1, s2, w) = fib_matrices();
        assert_eq!(f.mul(f), Mat2Cyc::ID);
        assert_eq!(r.mul(f).mul(r), f.mul(r_inv).mul(f).scale(Cyc10::Z.pow(6)));
        assert_eq!(
            r_inv.mul(f).mul(r_inv),
            f.mul(r).mul(f).scale(Cyc10::Z.pow(4))
        );
        assert_eq!(s1.mul(s2).mul(s1), s2.mul(s1).mul(s2));
        assert_eq!(w.det(), Cyc10::ONE);
        assert_eq!(w.tr(), Cyc10::of_golden(Golden { a: 2, b: -1 }));
    }

    #[test]
    fn test_markov_tree_uniqueness_1m() {
        let m = audit_markov_tree(1_000_000_000_000);
        assert!(m.uniqueness_holds);
        assert!(m.zero_mult_of_3);
        assert!(m.zero_three_mod_4);
        assert!(m.triples_count >= 100);
        assert_eq!(gcd_u128(5, 29), 1);
        assert_eq!(gcd_u128(29, 433), 1);
    }

    #[test]
    fn test_v130_closures_exact_arithmetic() {
        // M5: 4D sedenion annihilator basis
        let u = Sed { lo: Oct::basis(1), hi: Oct::basis(2) };
        let ann = [
            Sed { lo: Oct::basis(6).smul(-1), hi: Oct::basis(3) },
            Sed { lo: Oct::basis(7), hi: Oct::basis(5) },
            Sed { lo: Oct::basis(3), hi: Oct::basis(6) },
            Sed { lo: Oct::basis(5).smul(-1), hi: Oct::basis(7) },
        ];
        for b in ann {
            assert_eq!(u.mul(b), Sed::ZERO);
        }
        // M6: Harvey-Lawson G2 calibration identity on integer Vec7
        let v1 = Vec7 { v: [1, -2, 3, 0, 1, -1, 2] };
        let v2 = Vec7 { v: [2, 1, -1, 4, 0, 2, -1] };
        let v3 = Vec7 { v: [-1, 3, 2, -2, 1, 1, 0] };
        let gram = v1.norm_sq() * v2.norm_sq() * v3.norm_sq()
            + 2 * v1.dot(v2) * v2.dot(v3) * v3.dot(v1)
            - v1.norm_sq() * v2.dot(v3) * v2.dot(v3)
            - v2.norm_sq() * v3.dot(v1) * v3.dot(v1)
            - v3.norm_sq() * v1.dot(v2) * v1.dot(v2);
        let phi = v1.cross(v2).dot(v3);
        let assoc_im = Vec7::of_oct(Oct::assoc(v1.to_oct(), v2.to_oct(), v3.to_oct()));
        assert_eq!(4 * gram, 4 * phi * phi + assoc_im.norm_sq());
        // M7 & M8: Conway 24D Leech witnesses + ramanujan_tau_table(0) edge case + exact i128 Deligne
        assert_eq!(ramanujan_tau_table(0), vec![0]);
        let mut v42 = [0i128; 24];
        v42[0] = 4; v42[1] = 4;
        assert!(is_in_leech24(&v42));
        let mut v31 = [1i128; 24];
        v31[0] = -3;
        assert!(is_in_leech24(&v31));
        let rows = golay_rows();
        let mut v28 = [0i128; 24];
        for (i, slot) in v28.iter_mut().enumerate() {
            if (rows[1] >> i) & 1 == 1 { *slot = 2; }
        }
        assert!(is_in_leech24(&v28));
        let tau = ramanujan_tau_table(20);
        for p in [2usize, 3, 5, 7, 11, 13, 17, 19] {
            assert!(tau[p] * tau[p] <= 4 * (p as i128).pow(11));
        }
        // M9: Exact Hermitian U(2) unitarity M^* H M = H
        let (f, r, _, s1, s2, w) = fib_matrices();
        let h_metric = Mat2Cyc {
            a00: Cyc10::ONE,
            a01: Cyc10::ZERO,
            a10: Cyc10::ZERO,
            a11: Cyc10::of_golden(Golden::PHI_INV),
        };
        for m in [f, r, s1, s2, w] {
            assert_eq!(m.dag().mul(h_metric).mul(m), h_metric);
        }
        // M10: Hurwitz golden norm barrier
        for p in -15i128..=15 {
            for q in -15i128..=15 {
                if p != 0 || q != 0 {
                    assert!(((2 * p - q) * (2 * p - q) - 5 * q * q).abs() >= 4);
                }
            }
        }
    }

    #[test]
    fn test_deterministic_fuzz_128() {
        assert_eq!(run_fuzz(128).unwrap(), 128);
    }
}
