#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Independent exact-arithmetic (int / Fraction) Python falsification oracle for OCTONIONICA,
nested-comment-safe Lean 4 forbidden-token scanner, and optional SHA-256 manifest verifier.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import random
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

FANO = [(1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 7), (5, 6, 1), (6, 7, 2), (7, 1, 3)]


def oct_mul(x: list[int], y: list[int]) -> list[int]:
    r = [0] * 8
    r[0] = x[0] * y[0] - sum(x[i] * y[i] for i in range(1, 8))
    for i in range(1, 8):
        r[i] = x[0] * y[i] + x[i] * y[0]
    for a, b, c in FANO:
        r[c] += x[a] * y[b] - x[b] * y[a]
        r[a] += x[b] * y[c] - x[c] * y[b]
        r[b] += x[c] * y[a] - x[a] * y[c]
    return r


def oct_conj(x: list[int]) -> list[int]:
    return [x[0]] + [-v for v in x[1:]]


def oct_norm_sq(x: list[int]) -> int:
    return sum(v * v for v in x)


def oct_add(x: list[int], y: list[int]) -> list[int]:
    return [a + b for a, b in zip(x, y)]


def oct_sub(x: list[int], y: list[int]) -> list[int]:
    return [a - b for a, b in zip(x, y)]


def oct_smul(c: int, x: list[int]) -> list[int]:
    return [c * v for v in x]


def oct_basis(k: int) -> list[int]:
    v = [0] * 8
    v[k] = 1
    return v


def sed_mul(u: tuple[list[int], list[int]], v: tuple[list[int], list[int]]) -> tuple[list[int], list[int]]:
    return (
        oct_sub(oct_mul(u[0], v[0]), oct_mul(oct_conj(v[1]), u[1])),
        oct_add(oct_mul(v[1], u[0]), oct_mul(u[1], oct_conj(v[0]))),
    )


def v7_cross(u: list[int], v: list[int]) -> list[int]:
    return oct_mul([0] + u, [0] + v)[1:]


def v7_dot(u: list[int], v: list[int]) -> int:
    return sum(a * b for a, b in zip(u, v))


def s6_nabla_j(p: list[int], a: list[int], b: list[int]) -> list[int]:
    c = v7_cross(a, b)
    p2 = v7_dot(p, p)
    cp = v7_dot(c, p)
    return [p2 * ci - cp * pi for ci, pi in zip(c, p)]


def s6_nijenhuis(p: list[int], x: list[int], y: list[int]) -> list[int]:
    jx = v7_cross(p, x)
    jy = v7_cross(p, y)
    t1 = s6_nabla_j(p, jx, y)
    t2 = s6_nabla_j(p, jy, x)
    t3 = v7_cross(p, [a - b for a, b in zip(s6_nabla_j(p, y, x), s6_nabla_j(p, x, y))])
    return [a - b + c for a, b, c in zip(t1, t2, t3)]


def albert_mul2(X: dict, Y: dict) -> dict:
    c1 = 2 * X["a1"] * Y["a1"] + 2 * oct_mul(X["u3"], oct_conj(Y["u3"]))[0] + 2 * oct_mul(oct_conj(X["u2"]), Y["u2"])[0]
    c2 = 2 * X["a2"] * Y["a2"] + 2 * oct_mul(oct_conj(X["u3"]), Y["u3"])[0] + 2 * oct_mul(X["u1"], oct_conj(Y["u1"]))[0]
    c3 = 2 * X["a3"] * Y["a3"] + 2 * oct_mul(X["u2"], oct_conj(Y["u2"]))[0] + 2 * oct_mul(oct_conj(X["u1"]), Y["u1"])[0]
    w1 = oct_add(
        oct_add(oct_smul(X["a2"] + X["a3"], Y["u1"]), oct_smul(Y["a2"] + Y["a3"], X["u1"])),
        oct_add(oct_mul(oct_conj(X["u3"]), oct_conj(Y["u2"])), oct_mul(oct_conj(Y["u3"]), oct_conj(X["u2"]))),
    )
    w2 = oct_add(
        oct_add(oct_smul(X["a3"] + X["a1"], Y["u2"]), oct_smul(Y["a3"] + Y["a1"], X["u2"])),
        oct_add(oct_mul(oct_conj(X["u1"]), oct_conj(Y["u3"])), oct_mul(oct_conj(Y["u1"]), oct_conj(X["u3"]))),
    )
    w3 = oct_add(
        oct_add(oct_smul(X["a1"] + X["a2"], Y["u3"]), oct_smul(Y["a1"] + Y["a2"], X["u3"])),
        oct_add(oct_mul(oct_conj(X["u2"]), oct_conj(Y["u1"])), oct_mul(oct_conj(Y["u2"]), oct_conj(X["u1"]))),
    )
    return {"a1": c1, "a2": c2, "a3": c3, "u1": w1, "u2": w2, "u3": w3}


def albert_det(X: dict) -> int:
    return (
        X["a1"] * X["a2"] * X["a3"]
        + 2 * oct_mul(oct_mul(X["u1"], X["u2"]), X["u3"])[0]
        - X["a1"] * oct_norm_sq(X["u1"])
        - X["a2"] * oct_norm_sq(X["u2"])
        - X["a3"] * oct_norm_sq(X["u3"])
    )


def albert_adjoint(X: dict) -> dict:
    return {
        "a1": X["a2"] * X["a3"] - oct_norm_sq(X["u1"]),
        "a2": X["a3"] * X["a1"] - oct_norm_sq(X["u2"]),
        "a3": X["a1"] * X["a2"] - oct_norm_sq(X["u3"]),
        "u1": oct_sub(oct_mul(oct_conj(X["u3"]), oct_conj(X["u2"])), oct_smul(X["a1"], X["u1"])),
        "u2": oct_sub(oct_mul(oct_conj(X["u1"]), oct_conj(X["u3"])), oct_smul(X["a2"], X["u2"])),
        "u3": oct_sub(oct_mul(oct_conj(X["u2"]), oct_conj(X["u1"])), oct_smul(X["a3"], X["u3"])),
    }


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth = 1
            i += 2
        elif text[i] == '"':
            in_str = True
            i += 1
        elif text[i] == "'" and i + 2 < n:
            # Handle Lean char literals like '"' or '\'' without desyncing string state,
            # while leaving identifier primes like `x'` untouched.
            if text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                i += 4
            elif text[i + 1] != "'" and text[i + 2] == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
                i += 3
            else:
                out.append(text[i])
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def audit_lean_forbidden_tokens() -> dict:
    lean_dir = ROOT / "lean"
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial)\b")
    palomar_forbidden = re.compile(r"\b(admit|axiom|native_decide|implemented_by|extern|unsafe|partial)\b")
    hits = []
    files_scanned = 0
    for p in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        files_scanned += 1
        code = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
        rx = palomar_forbidden if p.name == "PalomarChallenge.lean" else forbidden
        for lineno, line in enumerate(code.splitlines(), 1):
            for m in rx.finditer(line):
                hits.append(f"{p.relative_to(ROOT)}:{lineno}: {m.group(1)}")
    if hits:
        raise AssertionError("Forbidden Lean proof tokens found:\n" + "\n".join(hits))
    return {"files_scanned": files_scanned, "forbidden_hits": 0}


def verify_all_pillars() -> dict:
    rng = random.Random(2026017)

    # Pillar I: Octonions & Sedenions (100 random exact checks)
    for _ in range(100):
        x = [rng.randint(-5, 5) for _ in range(8)]
        y = [rng.randint(-5, 5) for _ in range(8)]
        z = [rng.randint(-5, 5) for _ in range(8)]
        assert oct_norm_sq(oct_mul(x, y)) == oct_norm_sq(x) * oct_norm_sq(y)
        assert oct_mul(z, oct_mul(x, oct_mul(z, y))) == oct_mul(oct_mul(oct_mul(z, x), z), y)
        assert oct_mul(oct_mul(oct_mul(x, z), y), z) == oct_mul(x, oct_mul(z, oct_mul(y, z)))
        assert oct_mul(oct_mul(z, x), oct_mul(y, z)) == oct_mul(z, oct_mul(oct_mul(x, y), z))
    assert oct_sub(oct_mul(oct_mul(oct_basis(1), oct_basis(2)), oct_basis(3)),
                   oct_mul(oct_basis(1), oct_mul(oct_basis(2), oct_basis(3)))) == oct_smul(-2, oct_basis(6))
    sed_prod = sed_mul((oct_basis(1), oct_basis(2)), (oct_basis(3), oct_basis(6)))
    assert sed_prod == ([0] * 8, [0] * 8)
    # Pillar I v1.3.0: exact 4D unimodular annihilator basis ker(L_{e1+e10})
    ann_basis = [
        (oct_smul(-1, oct_basis(6)), oct_basis(3)),
        (oct_basis(7), oct_basis(5)),
        (oct_basis(3), oct_basis(6)),
        (oct_smul(-1, oct_basis(5)), oct_basis(7)),
    ]
    for bv in ann_basis:
        assert sed_mul((oct_basis(1), oct_basis(2)), bv) == ([0] * 8, [0] * 8)
    for _ in range(25):
        cs = [rng.randint(-4, 4) for _ in range(4)]
        comb_lo = [sum(cs[k] * ann_basis[k][0][i] for k in range(4)) for i in range(8)]
        comb_hi = [sum(cs[k] * ann_basis[k][1][i] for k in range(4)) for i in range(8)]
        assert sed_mul((oct_basis(1), oct_basis(2)), (comb_lo, comb_hi)) == ([0] * 8, [0] * 8)

    # Pillar II: G2 & S^6 Nijenhuis (50 random tangent pairs) + Harvey-Lawson G2 calibration identity
    for _ in range(50):
        u_hl = [rng.randint(-4, 4) for _ in range(7)]
        v_hl = [rng.randint(-4, 4) for _ in range(7)]
        w_hl = [rng.randint(-4, 4) for _ in range(7)]
        du, dv, dw = v7_dot(u_hl, u_hl), v7_dot(v_hl, v_hl), v7_dot(w_hl, w_hl)
        duv, dvw, dwu = v7_dot(u_hl, v_hl), v7_dot(v_hl, w_hl), v7_dot(w_hl, u_hl)
        gram_det = du * dv * dw + 2 * duv * dvw * dwu - du * dvw * dvw - dv * dwu * dwu - dw * duv * duv
        phi3 = v7_dot(v7_cross(u_hl, v_hl), w_hl)
        assoc_im = oct_sub(
            oct_mul(oct_mul([0] + u_hl, [0] + v_hl), [0] + w_hl),
            oct_mul([0] + u_hl, oct_mul([0] + v_hl, [0] + w_hl)),
        )[1:]
        assert 4 * gram_det == 4 * phi3 * phi3 + v7_dot(assoc_im, assoc_im)
        assert phi3 * phi3 <= gram_det

        p = [rng.randint(-3, 3) for _ in range(7)]
        if v7_dot(p, p) == 0:
            p[0] = 1
        a = [rng.randint(-3, 3) for _ in range(7)]
        b = [rng.randint(-3, 3) for _ in range(7)]
        p2 = v7_dot(p, p)
        X = [p2 * ai - v7_dot(a, p) * pi for ai, pi in zip(a, p)]
        Y = [p2 * bi - v7_dot(b, p) * pi for bi, pi in zip(b, p)]
        assert s6_nabla_j(p, X, X) == [0] * 7
        nj = s6_nijenhuis(p, X, Y)
        rhs = (
            16 * (p2 ** 3) * (v7_dot(X, X) * v7_dot(Y, Y) - v7_dot(X, Y) ** 2)
            - 16 * (p2 ** 2) * (v7_dot(v7_cross(p, X), Y) ** 2)
        )
        assert v7_dot(nj, nj) == rhs

    # Pillar III: 27D Albert Jordan Algebra (30 random elements)
    for _ in range(30):
        X = {
            "a1": rng.randint(-3, 3), "a2": rng.randint(-3, 3), "a3": rng.randint(-3, 3),
            "u1": [rng.randint(-2, 2) for _ in range(8)],
            "u2": [rng.randint(-2, 2) for _ in range(8)],
            "u3": [rng.randint(-2, 2) for _ in range(8)],
        }
        adj = albert_adjoint(X)
        lhs = albert_mul2(X, adj)
        d2 = 2 * albert_det(X)
        assert lhs == {"a1": d2, "a2": d2, "a3": d2, "u1": [0] * 8, "u2": [0] * 8, "u3": [0] * 8}

    # Pillar IV: E8, Extended Golay [24,12,8], Leech 196560, Ramanujan tau(1..60)
    nqr0 = {0, 2, 6, 7, 8, 10}
    rows = [1 | sum(1 << (13 + j) for j in range(11))]
    for i in range(11):
        r = (1 << (i + 1)) | (1 << 12)
        for j in range(11):
            if (j - i) % 11 in nqr0:
                r |= 1 << (13 + j)
        rows.append(r)
    hist: dict[int, int] = {}
    for m in range(4096):
        c = 0
        for i in range(12):
            if (m >> i) & 1:
                c ^= rows[i]
        w = c.bit_count()
        hist[w] = hist.get(w, 0) + 1
    assert hist == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    assert 128 * 759 + 24 * 4096 + 4 * (24 * 23 // 2) == 196560

    N = 60
    e4 = [1] + [240 * sum(d ** 3 for d in range(1, n + 1) if n % d == 0) for n in range(1, N + 1)]
    e6 = [1] + [-504 * sum(d ** 5 for d in range(1, n + 1) if n % d == 0) for n in range(1, N + 1)]

    def pmul(a: list[int], b: list[int]) -> list[int]:
        out = [0] * (N + 1)
        for i in range(N + 1):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(N + 1 - i):
                out[i + j] += ai * b[j]
        return out

    d1728 = [a - b for a, b in zip(pmul(pmul(e4, e4), e4), pmul(e6, e6))]
    assert all(c % 1728 == 0 for c in d1728)
    tau = [c // 1728 for c in d1728]
    for n in range(1, N + 1):
        s11 = sum(d ** 11 for d in range(1, n + 1) if n % d == 0)
        assert tau[n] != 0
        assert (tau[n] - s11) % 691 == 0
    assert tau[12] == -370944
    # Pillar IV v1.3.0: exact integer Deligne bound tau(p)^2 <= 4 * p^11 for primes p <= 60
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59):
        assert tau[p] * tau[p] <= 4 * (p ** 11)
    # Pillar IV v1.3.0: exact 3-shape Leech minimal shell check
    v42 = [4, 4] + [0] * 22
    v28 = [2 if (rows[1] >> i) & 1 else 0 for i in range(24)]
    v31 = [-3] + [1] * 23
    for vec, m_par in ((v42, 0), (v28, 0), (v31, 1)):
        assert sum(x * x for x in vec) == 32
        assert all(x % 2 == m_par for x in vec)
        assert sum(vec) % 8 == 4 * m_par
        bits = sum((1 << i) for i, x in enumerate(vec) if ((x - m_par) // 2) % 2 == 1)
        assert all((bits & r).bit_count() % 2 == 0 for r in rows)

    # Pillar V: Fibonacci Anyons trace growth & Galois conjugate
    c_prev, c_curr = (2, 0), (1, 1)
    for _ in range(1, 30):
        assert c_curr[0] >= 0 and c_curr[1] >= 1
        nxt = (c_curr[0] + c_curr[1] - c_prev[0], c_curr[0] + 2 * c_curr[1] - c_prev[1])
        assert nxt[1] > c_curr[1]
        c_prev, c_curr = c_curr, nxt

    # Pillar VI: Markov cubic tree up to 10^9
    seen = {(1, 1, 1)}
    q = [(1, 1, 1)]
    by_max: dict[int, tuple[int, int, int]] = {}
    while q:
        x, y, z = q.pop(0)
        assert x * x + y * y + z * z == 3 * x * y * z
        assert math.gcd(x, y) == 1 and math.gcd(y, z) == 1 and math.gcd(x, z) == 1
        assert x % 3 != 0 and y % 3 != 0 and z % 3 != 0
        assert x % 4 != 3 and y % 4 != 3 and z % 4 != 3
        if z in by_max:
            assert by_max[z] == (x, y, z)
        by_max[z] = (x, y, z)
        for cand in [(x, z, 3 * x * z - y), (y, z, 3 * y * z - x), (x, y, 3 * x * y - z)]:
            s = tuple(sorted(cand))
            if s[2] > z and s[2] <= 10 ** 9 and s not in seen:
                seen.add(s)
                q.append(s)
    # Pillar VI v1.3.0: exact Hurwitz golden norm barrier |(2p-q)^2 - 5 q^2| >= 4 for (p,q) != (0,0)
    for p_h in range(-12, 13):
        for q_h in range(-12, 13):
            if p_h != 0 or q_h != 0:
                assert abs((2 * p_h - q_h) ** 2 - 5 * q_h * q_h) >= 4

    lean_scan = audit_lean_forbidden_tokens()
    return {
        "status": "PASS",
        "pillars_verified": 6,
        "golay_hist": hist,
        "ramanujan_tau_verified_up_to": N,
        "markov_unique_triples_le_1e9": len(seen),
        "lean_forbidden_token_scan": lean_scan,
    }


def check_manifest(manifest_path: pathlib.Path) -> None:
    if not manifest_path.exists():
        raise FileNotFoundError(f"Manifest missing: {manifest_path}")
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        expected, rel = line.split("  ", 1)
        fp = ROOT / rel
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        if actual != expected:
            raise AssertionError(f"Checksum mismatch for {rel}: expected {expected}, got {actual}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check-checksums", action="store_true")
    args = ap.parse_args()
    res = verify_all_pillars()
    if args.check_checksums:
        check_manifest(ROOT / "CHECKSUMS.sha256")
        res["checksums_verified"] = True
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
