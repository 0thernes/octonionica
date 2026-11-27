# OCTONIONICA

**A zero-Mathlib Lean 4.35.0 formalization, over the integers, of classical identities for octonions, $S^6$, the Albert algebra, $E_8$ and the Golay code, Ramanujan $\tau$, Fibonacci anyons and Markov triples, with Rust/Node/Python cross-checks, an AMS-LaTeX preprint and a WebGL2 + AudioWorklet visualization. No new theorems are claimed.**

[![CI](https://github.com/0thernes/octonionica/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/octonionica/actions/workflows/ci.yml)
[![Pages](https://github.com/0thernes/octonionica/actions/workflows/pages.yml/badge.svg)](https://0thernes.github.io/octonionica/)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(zero--Mathlib)-2563eb)](./lean/lean-toolchain)
[![Rust Safe](https://img.shields.io/badge/Rust-forbid(unsafe__code)-ea580c)](./native/src/lib.rs)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-059669)](./LICENSE)
[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Build Standard v1.2.0](https://img.shields.io/badge/Build%20Standard-v1.2.0-7c3aed)](./repo.yaml)

![OCTONIONICA Social Preview](./docs/media/social-preview.svg)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA — ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **Version:** `v1.1.0` (see [`CHANGELOG.md`](./CHANGELOG.md) and [`ERRATA.md`](./ERRATA.md) for all 2026-11-26 statement-audit & Round-2 hardening resolutions)
- **Live 3D Observatory:** [https://0thernes.github.io/octonionica/](https://0thernes.github.io/octonionica/)
- **Interactive Lean 4 Proof Blueprint:** [https://0thernes.github.io/octonionica/blueprint/](https://0thernes.github.io/octonionica/blueprint/)
- **Preprint PDF:** [`dist/Donahue_2026_Octonionica.pdf`](./dist/Donahue_2026_Octonionica.pdf) (16 pages, zero warnings; arXiv tarball [`dist/arxiv_submission.tar.gz`](./dist/arxiv_submission.tar.gz) bundles `main.bbl`; all 34 bibliography entries audited live against Crossref for year, title/container consistency, and non-retraction — 29/29 live DOIs + 5 historical/URL entries, 0 failures)
- **Navigation:** [`INDEX.md`](./INDEX.md) · [`SUMMARY.md`](./SUMMARY.md) · [`CLAIMS.md`](./CLAIMS.md) · [`LIMITATIONS.md`](./LIMITATIONS.md) · [`ERRATA.md`](./ERRATA.md) · [`REPLICATION.md`](./REPLICATION.md) · [`docs/submission-packet.md`](./docs/submission-packet.md)

---

## What This Repository Is

- **All mathematical statements are classical.** The contribution is a dependency-free Lean 4.35.0 formalization with multi-language cross-checks, not new mathematics. Original sources include the Degen–Graves eight-square identity, Moufang's laws (1935), the Cayley–Dickson construction (Schafer 1954), Jordan–von Neumann–Wigner (1934), Albert (1934), and Freudenthal (1985) for $J_3(\mathbb{O})$, Eckmann–Frölicher and Ehresmann–Libermann (1951) and Gray (1970) for the non-integrability of the octonionic almost complex structure on $S^6$, Golay (1949) for the $[24,12,8]$ code, Conway (1969) for the Leech lattice, Serre (1973, Ch. VII) for modular forms, Freedman–Larsen–Wang (2002) for Fibonacci braid density, and Frobenius (1913) for the Markov congruences.
- **Prior formalizations:** Octonions and the 7D cross product are formalized in the Isabelle/HOL AFP entry *Octonions* (Koutsoukou-Argyraki, 2018); a Lean 4 formalization of $E_8$ sphere-packing optimality exists in the *Sphere-Packing-Lean* project.
- **Verification scope (`v1.1.0`):** All **108 explicitly audited non-private declarations** and an exhaustive metaprogrammatic `Lean.collectAxioms` sweep across all **662 `Octonionica.*` declarations** are kernel-checked by Lean 4.35.0 (`lake build`, `leanchecker --fresh`) using only `propext`, `Classical.choice`, and `Quot.sound`. The 8 comparator targets in `lean/comparator.json` (strengthened in `v1.1.0` to include `s6_nijenhuis_nowhere_zero_on_complex_ortho`, `two_e8_basis_gram_eq_cartan`, `two_e8_minimal_shell_exact_240`, `fib_mac_lane_pentagon_matrix`, `markov_positive_mod4_classification`, and 3 perturbed-definition refutations) and their dependency closure are accepted by 6 independent sandboxed kernels in `lake comparator --paranoid` (Ubuntu CI), complemented by a 3-attack live negative kernel tamper-rejection suite (`scripts/test_negative_kernel.py`). Declarations outside that closure (for example `fib_mac_lane_pentagon_exact` and `markov_hurwitz_lagrange_barrier`) are checked by Lean and `leanchecker` only.
- **Integer models:** Statements are over $\mathbb{Z}$ (cleared denominators). The real octonions, the smooth manifold $S^6$, the Leech lattice $\Lambda_{24}$, the modular $j$-function, and the Monster group are not formalized.
- **Audited and upgraded on 2026-11-26** following an independent statement audit and 3-cycle Round-2 hardening; see [`ERRATA.md`](./ERRATA.md), [`docs/reviews/2026-11-26-hardening-cycles.md`](./docs/reviews/2026-11-26-hardening-cycles.md), and the [independent statement audit log](https://github.com/0thernes/0thernes-research-archive/blob/main/docs/reviews/2026-11-26-statement-audit.md).

---

## Six Topics (108 Explicit + 662 Exhaustive Audited Lean 4.35.0 Declarations)

| Pillar | Topic (related open problem, not addressed) | What Lean proves (`lean/OctonionicaProofs/`) | Cross-checks outside Lean (`native/`, `scripts/`) |
|---|---|---|---|
| **I** | Octonions $\mathbb{O}(\mathbb{Z})$ & Sedenions $\mathbb{S}(\mathbb{Z})$ (`QM-020`) | Degen–Graves 8-square composition law, all three Moufang identities for all $x,y,z$ (zero-expansion Teichmüller proof), non-associativity $[e_1,e_2,e_3]=-2e_6$, explicit sedenion zero divisor $(e_1+e_{10})(e_3+e_{14})=0$ and its nonzero integer rescalings, refutation of the 16-square law, plus perturbed-Fano refutation | Exact BigInt/i128/Python cross-check + 2,400 property trials + 512 Rust fuzz trials |
| **II** | 7D Cross Product & $S^6$ (`XGEOM-031`, `GR-057`) | 7D Lagrange norm, totally skew 3-form $\varphi$, Malcev–Jacobi associator defect $2J(u,v,w)=-3\operatorname{Im}([u,v,w]_{\mathbb{O}})$, two explicit non-commuting derivations of $\mathbb{O}(\mathbb{Z})$, nearly Kähler identity $(\widetilde{\nabla}_X J)X=0$, and the integer identity $\|\widetilde{N}_J(p;X,Y)\|^2 = 16\|p\|^6(\|X\|^2\|Y\|^2-\langle X,Y\rangle^2)-16\|p\|^4\langle J_p X, Y\rangle^2$ strictly $>0$ for nonzero complex-orthogonal pairs (`s6_nijenhuis_nowhere_zero_on_complex_ortho`, in `T2`). Smooth $S^6$ manifold, calibration, and $\dim\mathfrak{g}_2=14$ are not formalized. | Exact integer + 3D WebGL2 tangent-frame probe & 48 kHz AudioWorklet sonification |
| **III** | 27D Albert Algebra $J_3(\mathbb{O})$ (`QM-020`) | Commutativity, Freudenthal quadratic adjoint $X\circ_2 X^\#=2\det(X)I_3$, 27-component cubic Cayley–Hamilton identity for all $X$, unnormalized rank-one elements $P(u,v)$ with $P^\#=0$, $\det P=0$, and $P\circ_2 P=2\operatorname{Tr}(P)P$ ($P/\operatorname{Tr}P$ is idempotent over $\mathbb{Q}$; primitivity & $\mathbb{OP}^2$ parametrization unformalized), Jordan identity checked on one explicit pair (universal Jordan identity unformalized) | Safe Rust + Node + Python 27-coordinate exact verification |
| **IV** | $2E_8$ Basis & 240-Shell, Golay $[24,12,8]$, Conway Arithmetic & Ramanujan $\tau$ (`ALG-058`, `NT-028`) | $2E_8$ additive closure & `normSq % 8 = 0`, **explicit 8-vector simple root basis linked to `e8Cartan` (`two_e8_basis_gram_eq_cartan`: Gram $= 4G_{E_8}$, $\det G_{E_8}=1$)**, **sound, complete, duplicate-free 240-vector minimal shell enumeration (`two_e8_minimal_shell_exact_240`: $\forall x,\, x\in\text{shell} \leftrightarrow x\in 2E_8 \land N(x)=8$)**, perturbed-$2E_8$ refutation, exhaustive 4,096-codeword Golay weight enumerator $(1,759,2576,759,1,0)$, arithmetic check $128\cdot 759+24\cdot 4096+4\cdot 276=196{,}560$ and $196{,}560+324=196{,}884$ (Leech lattice & Monster unformalized), $1728\mid E_4^3-E_6^2$ up to $q^{20}$, $\tau(n)\equiv\sigma_{11}(n)\pmod{691}$, four Hecke instances, and $\tau(n)\neq 0$ for $1\le n\le 20$ | Rust exact $\tau(n)\bmod 691$ and $\tau(n)\neq 0$ for $1\le n\le 120$, Deligne bound for primes $p\le 113$ (sanity checks; published verification of Lehmer's conjecture goes far beyond) |
| **V** | Fibonacci Anyons (`ALG-065`, `CM-011`) | Exact $\mathbb{Z}[\phi]\hookrightarrow\mathbb{Z}[\zeta_{10}]$ embedding, $\tilde{F}^2=I_2$, **direct $3\times 3$ matrix Mac Lane Pentagon built from $\tilde{F}$ (`fib_mac_lane_pentagon_matrix`, 0 axioms, in `T5`)**, perturbed-$\tilde{F}$ refutation, both hexagon equations in the chosen gauge, Artin $B_3$ braid relation $\sigma_1\sigma_2\sigma_1=\sigma_2\sigma_1\sigma_2$, and $(\sigma_1\sigma_2^{-1})^k \neq I_2$ for every $k \ge 1$ | Exact cyclotomic $O(k)$ matrix powers & Bloch/SU(2) density visualization |
| **VI** | Markov Triples (`NT-083`) | Vieta strict positive descent, $3\nmid m$, **full positive `mod 4` classification (`markov_positive_mod4_classification`, in `T6`)** implying $m\not\equiv 0,3\pmod{4}$, infinite Fibonacci & Pell branches for all $k$, shared-maximum divisor relation $z\mid(x_1y_2-x_2y_1)(x_1y_2+x_2y_1)$ (necessary condition, does not imply uniqueness), and elementary inequality $0<9m^2-4<9m^2$ (`markov_hurwitz_lagrange_barrier`; Hurwitz's $\sqrt{5}$ and Lagrange spectrum unformalized) | Rust BFS: 231 triples with maximum $\le 10^{15}$, all maxima distinct (bounded sanity check far below published ranges) |

---

## Quickstart

All core verification stacks require **zero external runtime dependencies** (Node.js 22+, Python 3.11+, stable Rust, and Lean 4.35.0):

```bash
# 1. Safe native Rust oracle (#![forbid(unsafe_code)]), Clippy (-D warnings), full audit & 512 fuzz cases
cd native && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512 && cd ..

# 2. Node.js full verification suite with mandatory Rust differential parity (11 core + 2,400 properties + 8/8 mutants + golden + 7 STRIDE/EIO HTTP tests)
REQUIRE_RUST_ORACLE=1 npm run verify:all

# 3. Exact Python falsifier, SHA-256 checksums, verbatim README axiom guard, Draft 2020-12 schema/link integrity, live Crossref citation check, and OpenSSL X.509 .tsr + 3-calendar .ots timestamps
python3 scripts/verify_exact.py --check-checksums
python3 scripts/check_readme_axioms.py
python3 scripts/check_repo_integrity.py
python3 scripts/check_citations.py
python3 scripts/stamp_timestamps.py --verify

# 4. Zero-Mathlib Lean 4.35.0 build, 108 explicit + 662-decl exhaustive axiom audit, live 3-attack negative kernel tamper suite, and 6-kernel comparator on the 8 Palomar targets
cd lean && lake build && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution && lake comparator --config comparator.json --paranoid && cd ..
python3 scripts/test_negative_kernel.py

# 5. Launch the local hardened 3D WebGL2 + 48 kHz AudioWorklet Observatory
npm start
# Open http://127.0.0.1:4173/
```

Or run the full clean-room reproduction sequence via `just`:

```bash
just reproduce
```

---

## Usage Examples

Three standalone, dependency-free scripts under [`examples/`](./examples/README.md) exercise all six exceptional pillars end-to-end:

```bash
# Run all three runnable examples at once
npm run examples

# Or invoke each individually:
node examples/01_octonions_s6_and_albert.mjs
node examples/02_e8_golay_and_ramanujan.mjs
node examples/03_fibonacci_anyons_and_markov.mjs
```

```js
import { octMul, octAssociator, octBasis, albertMul2, albertAdjoint, albertDet } from "./src/engine/octonionica-core.js";

// Strict non-associativity on cyclic Fano plane: [e1, e2, e3] = -2 e6
const defect = octAssociator(octBasis(1), octBasis(2), octBasis(3));
console.log("Associator [e1,e2,e3]:", defect); // [0n, 0n, 0n, 0n, 0n, 0n, -2n, 0n]
```

---

## Verbatim Lean 4.35.0 Kernel Axiom Audit

Audited automatically by [`lean/VerifyAxioms.lean`](./lean/VerifyAxioms.lean) (`results/lean_axioms.txt`) and guarded verbatim by [`scripts/check_readme_axioms.py`](./scripts/check_readme_axioms.py). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms across all **108 explicit declarations** and the **662-declaration exhaustive metaprogrammatic `Lean.collectAxioms` sweep** (all 8 Palomar comparator contracts below):

```text
'Octonionica.Palomar.t1_octonions_moufang_and_sedenions' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.t2_g2_cross_product_and_s6_nijenhuis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.t3_albert_jordan_and_freudenthal_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.t4_e8_golay_leech_and_ramanujan_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.t5_fibonacci_anyons_coherence_and_infinite_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Octonionica.Palomar.t6_markov_tree_and_uniqueness_obstructions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Octonionica.Palomar.t7_non_vacuity_sanity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.prove_all_octonionica_theorems' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Pre-Registered Statistical Illustrations & Performance Budgets

- **20-Seed Box–Muller Haar Paired Study (`scripts/stats_eval.mjs` -> `results/stats_eval.json`, schema `octonionica-stats-v2`, locked in [`docs/preregistration.md`](./docs/preregistration.md)):**
  - All 4 directional illustrations (`H1`–`H4`, including two-arm stochastic `H4`: 100-step vs. 400-step Fibonacci covering radius over a 64-point $S^2$ grid) yield exact $2^{20} = 1{,}048{,}576$ paired sign-flip permutation $p_{\text{raw}} = 9.537\times 10^{-7}$, Holm–Bonferroni $p_{\text{Holm}} = 3.815\times 10^{-6} < 0.01$, Cliff's $\delta = 1.0000$, and Hedges' $g \in [3.59, 56.89]$. Notably, `H2` ($10.723 \pm 0.261$, 95% CI $[10.613, 10.836]$) strictly brackets the exact analytical Haar expectation $\mathbb{E}[\|N_J\|^2] = \frac{32}{3} = 10.6667$.
  - **True-Null Calibration Control (`H0_null`):** Two independent Haar $S^{15}$ sedenion batches (`batch_a = 0.1410 ± 0.0077` vs. `batch_b = 0.1440 ± 0.0080`) yield two-sided exact $p = 0.1830 > 0.01$ (**NOT rejected**), verifying honest calibration under a true null.
- **Hardware-Tagged Anti-Hoisted Kernel Benchmarks (`scripts/bench.mjs` -> `results/benchmarks.json`, [`docs/benchmarks.md`](./docs/benchmarks.md)):** 5/5 computational kernels evaluated on varied per-iteration inputs pass inside their latency budgets (`13.20/35`, `1.15/8`, `0.28/10`, `0.16/4`, `0.10/8` ms). Both `npm run stats` and `npm run bench` are read-only by default (pass `--write` to update `results/*.json`).

---

## Limitations

Full epistemic boundaries are documented in [`LIMITATIONS.md`](./LIMITATIONS.md), [`CLAIMS.md`](./CLAIMS.md), [`ERRATA.md`](./ERRATA.md), [`docs/statement-fidelity.md`](./docs/statement-fidelity.md), and [`docs/MEGA_ATLAS_CROSSCHECK.md`](./docs/MEGA_ATLAS_CROSSCHECK.md):

1. **Zero overarching open conjectures claimed solved (`0 / 1,900` in `0thernes/unsolved-problems-mega-atlas`):**
   - Pillar II proves an integer polynomial identity for a cleared-denominator expression of the Nijenhuis tensor over $\mathbb{Z}^7$. Its identification with the Nijenhuis tensor of the octonionic almost complex structure on the real smooth manifold $S^6$ is an informal step outside Lean. Non-integrability of that structure is classical (Eckmann–Frölicher; Ehresmann–Libermann, 1951). Whether $S^6$ admits *any* integrable complex structure (`XGEOM-031`) remains **OPEN** and is not addressed.
   - Pillar IV proves the $2E_8$ basis/240-vector minimal shell, the 4,096-codeword Golay weight enumerator, Conway's natural-number arithmetic identities (without formalizing the Leech lattice or Monster), and $\tau(n) \neq 0$ for $1 \le n \le 20$ in Lean ($1 \le n \le 120$ in Rust). These bounded $\tau$ checks are sanity checks far below published verification records; Lehmer's conjecture for all $n \ge 1$ (`NT-028`) remains **OPEN**.
   - Pillar VI proves Vieta descent, $3\nmid m$, the positive `mod 4` classification, infinite Fibonacci/Pell branches, and a shared-maximum divisor relation, and checks uniqueness for the 231 triples with maximum $\le 10^{15}$ in Rust (far below published ranges). The Markov uniqueness conjecture (`NT-083`) remains **OPEN**.
   - Physical M-theory / $G_2$-holonomy compactifications (`GR-057`), exceptional quantum mechanics (`QM-020`), Monstrous Moonshine vertex-operator representations (`ALG-058`), and physical fractional quantum Hall / anyon hardware realizations (`CM-011`) are outside the formal scope.
2. **Preprint status & AI disclosure:** This repository and manuscript are an independent research preprint (not externally peer reviewed; no external DOI or arXiv ID is claimed prior to confirmation), produced with transparent AI assistance under human architectural direction and verified by independent formal proof kernels and exact computational oracles.

---

## Maintenance Status

- **Status:** `active` — actively maintained by Alexander Stephen Donahue (`@0thernes`).
- **Cryptographic Provenance:** All 68 tracked release artifacts normalized to canonical LF, hashed in [`CHECKSUMS.sha256`](./CHECKSUMS.sha256), dual-timestamped via OpenSSL X.509-verified DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`) and 3-calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`), and attested via GitHub SLSA Build Provenance on CI and Releases.
- **License:** Code under [Apache-2.0](./LICENSE); manuscript and documentation under [CC-BY-4.0](./LICENSE-DOCS) (see [`REUSE.toml`](./REUSE.toml) and [`NOTICE`](./NOTICE)).
