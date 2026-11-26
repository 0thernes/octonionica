# Executable Examples

Run all three self-contained examples from the repository root with zero external dependencies:

```bash
npm run examples
```

1. [`01_octonions_s6_and_albert.mjs`](./01_octonions_s6_and_albert.mjs) — Demonstrates Fano-plane Octonion multiplication (`O(Z)`), 16D Sedenion zero-divisor collapse, the $S^6$ constant-norm Nijenhuis obstruction (`||N_J||^2 = 16`), and the 27D Albert Jordan algebra $J_3(\mathbb{O})$ / Cayley Plane $\mathbb{OP}^2$.
2. [`02_e8_golay_and_ramanujan.mjs`](./02_e8_golay_and_ramanujan.mjs) — Enumerates the 240 roots of $E_8$, verifies the Extended Binary Golay `[24,12,8]` weight enumerator (`1, 759, 2576, 759, 1`), derives the Leech kissing number `196,560`, and checks Ramanujan's $\tau(n) \equiv \sigma_{11}(n) \pmod{691}$.
3. [`03_fibonacci_anyons_and_markov.mjs`](./03_fibonacci_anyons_and_markov.mjs) — Verifies Fibonacci anyon $F/R$ Hexagon & Artin $B_3$ Yang–Baxter coherence over exact $\mathbb{Z}[\zeta_{10}]$, demonstrates the Galois-conjugate infinite-order trace growth, and traverses the Markov cubic tree.
