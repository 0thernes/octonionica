#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Count Pillar IV shells from the Lean coordinates and compare their theta series.

Run after building OctonionicaProofs.Spec. This is a finite differential test.
"""

from collections import Counter
from itertools import product
import json
from math import isqrt
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
N = 60


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual}, expected {expected}")


def shells(dimension, weights, limit):
    """Count vectors by squared norm in the integer coordinates of IsInLeech24."""
    bound = isqrt(limit)
    counts = Counter()
    # Setting any coordinates to zero forces even parity. For a given Golay
    # word the remaining constraints are symmetric within each bit class.
    for m in ((0, 1) if dimension == 24 else (0,)):
        for weight, multiplicity in weights.items():
            states = {(0, 0): multiplicity}
            for i in range(dimension):
                residue = m + 2 * (i < weight)
                values = [x for x in range(-bound, bound + 1) if x % 4 == residue]
                next_states = Counter()
                for (norm, total), count in states.items():
                    for x in values:
                        if norm + x * x <= limit:
                            next_states[norm + x * x, (total + x) % 8] += count
                states = next_states
            for (norm, total), count in states.items():
                if total == 4 * m:
                    counts[norm] += count
    return counts


def check_roots(roots, data):
    """Check the Sylvester transform without dividing by sqrt(8)."""
    check(len(roots), 240, "root count")
    check(len(set(map(tuple, roots))), 240, "distinct roots")
    check(len(roots), data["e8_kissing_number"], "stored root count")

    # At the Sylvester endpoint of the F8 fold the period matrix, in
    # doubled coordinates, is B = 4I + H. Since H^2 = 8I, a vector v
    # belongs to B Z^8 exactly when (4I - H)v vanishes modulo 8.
    h = [[(-1) ** (i & j).bit_count() for j in range(8)] for i in range(8)]
    check(h[0], [1] * 8, "Sylvester constant row")
    for i, j in product(range(8), repeat=2):
        check(sum(h[i][k] * h[k][j] for k in range(8)), 8 * (i == j), f"H^2 entry {i},{j}")

    def label(x):
        return tuple((4 * t - sum(a * b for a, b in zip(row, x))) % 8 for t, row in zip(x, h))

    centres = {label([s * (i == j) for j in range(8)]) for i in range(8) for s in (-2, 2)}
    check(len(centres), 16, "distinct motif centres")

    supports = Counter()
    steps = []
    for x in roots:
        check(len(x), 8, "root dimension")
        check(sum(t * t for t in x), 8, "root norm")
        check(sum(x) % 4, 0, "root sum")
        check(len({t % 2 for t in x}), 1, "root parity")
        steps.append(label(x))
        y = [sum(a * b for a, b in zip(row, x)) for row in h]
        supports[sum(t != 0 for t in y)] += 1
    check(supports, {1: 16, 4: 224}, "Hadamard support sizes")
    spinors = sum(x[0] % 2 for x in roots)
    check(spinors, data["e8_spinor_roots"], "stored spinor count")
    check(len(roots) - spinors, data["e8_integer_roots"], "stored integer count")
    for p in centres:
        neighbours = Counter(tuple((a + b) % 8 for a, b in zip(p, step)) for step in steps)
        check(neighbours, {q: 16 for q in centres - {p}}, f"contacts from {p}")

    # X^T X = 240 I gives the entire nonzero Gram spectrum in dimension eight.
    for i, j in product(range(8), repeat=2):
        check(sum(x[i] * x[j] for x in roots), 240 * (i == j), f"root moment {i},{j}")


def verify(rows, roots, e4, tau, data):
    check_roots(roots, data)
    check(len(rows), 12, "generator size")
    words = {0}
    for row in rows:
        check(0 <= row < 1 << 24, True, "generator width")
        check(all((r & row).bit_count() % 2 == 0 for r in rows), True, "self-orthogonality")
        words |= {c ^ row for c in words}
    check(len(words), 4096, "code size")
    weights = Counter(c.bit_count() for c in words)
    check(weights, {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, "weight enumerator")
    check({str(w): v for w, v in weights.items()}, data["golay_24_12_8_weight_enumerator"], "stored weights")

    # Shorten on both sides of every octad. On the 16 remaining positions
    # the all-ones word and four independent balanced generators give RM(1,4).
    # Every nonzero combination of the four is balanced, so their columns
    # run once through all 16 binary patterns by character orthogonality.
    inside, outside = {0: 1, 8: 1}, {0: 1, 8: 30, 16: 1}
    for octad in (c for c in words if c.bit_count() == 8):
        check(Counter(c.bit_count() for c in words if c & octad == c), inside, f"octad {octad}")
        check(Counter(c.bit_count() for c in words if not c & octad), outside, f"octad complement {octad}")
    check(shells(16, outside, 32), {0: 1, 32: 4320}, "Barnes-Wall minimum")

    # On an octad x/2 belongs to 2E8. The squared norm of x is 32n
    # for the nth E4 coefficient, whereas the full lattice uses 16n.
    check(len(e4), N + 1, "E4 length")
    check(shells(8, inside, 32 * N), {32 * n: v for n, v in enumerate(e4)}, "E8 shells")
    table = data["ramanujan_tau_1_to_60"]
    check([r["n"] for r in table], list(range(1, N + 1)), "tau indices")
    check(tau[0], 0, "tau constant term")
    check([str(v) for v in tau[1:]], [r["tau"] for r in table], "tau values")

    leech = shells(24, weights, 16 * N)
    check(leech[32], data["leech_kissing_number"], "stored Leech count")
    check(all(k % 16 == 0 for k in leech), True, "Leech norm divisibility")
    for n in range(N + 1):
        cube = sum(e4[i] * e4[j] * e4[n - i - j] for i in range(n + 1) for j in range(n - i + 1))
        check(leech[16 * n], cube - 720 * tau[n], f"Leech coefficient {n}")
    print(f"PASS: {len(roots)} roots, {weights[8]} octad splits, E8 and Leech through q^{N}.")
    print(f"Leech coefficients at q^2 and q^{N}: {leech[32]} and {leech[16 * N]}.")


if __name__ == "__main__":
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "../test/LatticeShells.lean"], cwd=ROOT.joinpath("lean"), text=True
    )
    data = json.loads(ROOT.joinpath("data", "e8_golay_ramanujan.json").read_text(encoding="utf-8"))
    verify(*map(json.loads, output.splitlines()), data)
