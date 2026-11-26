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
- **Live 3D Observatory:** [https://0thernes.github.io/octonionica/](https://0thernes.github.io/octonionica/)
- **Interactive Lean 4 Proof Blueprint:** [https://0thernes.github.io/octonionica/blueprint/](https://0thernes.github.io/octonionica/blueprint/)
- **Preprint PDF:** [`dist/Donahue_2026_Octonionica.pdf`](./dist/Donahue_2026_Octonionica.pdf) (13 pages, zero warnings; all 29 DOIs in `paper/refs.bib` resolve on Crossref, but two entries cite the wrong work, see [`ERRATA.md`](./ERRATA.md))
- **Navigation:** [`INDEX.md`](./INDEX.md) · [`SUMMARY.md`](./SUMMARY.md) · [`CLAIMS.md`](./CLAIMS.md) · [`LIMITATIONS.md`](./LIMITATIONS.md) · [`ERRATA.md`](./ERRATA.md) · [`REPLICATION.md`](./REPLICATION.md)

---

## What This Repository Is

- **All mathematical statements are classical.** The contribution is a dependency-free Lean formalization with cross-checks in other languages, not new mathematics. Original sources include the Degen–Graves eight-square identity, Moufang's laws, the Cayley–Dickson construction, Jordan–von Neumann–Wigner, Albert and Freudenthal for $J_3(\mathbb{O})$, Eckmann–Frölicher and Ehresmann–Libermann (1951) for the non-integrability of the octonionic almost complex structure on $S^6$, Golay (1949) for the $[24,12,8]$ code, Conway (1969) for the Leech lattice, Freedman–Larsen–Wang (2002) for Fibonacci braid density, and Frobenius (1913) for the Markov congruences.
- **Prior formalizations:** octonions and the 7D cross product are formalized in the Isabelle AFP entry *Octonions* (Koutsoukou-Argyraki, 2018); a Lean formalization of $E_8$ sphere-packing optimality exists in the Sphere-Packing-Lean project.
- **Verification scope:** the 93 audited declarations are kernel-checked by Lean (`lake build`, `leanchecker --fresh`) using only `propext`, `Classical.choice` and `Quot.sound`. The 8 comparator targets in `lean/comparator.json` and their dependency closure (3,636 declarations) were also accepted by 6 independent kernels in `lake comparator --paranoid` (Ubuntu CI). Declarations outside that closure, for example `fib_mac_lane_pentagon_exact` and `markov_hurwitz_lagrange_barrier`, were checked by Lean and `leanchecker` only.
- **Integer models:** statements are over $\mathbb{Z}$ (cleared denominators). The real octonions, the manifold $S^6$, the Leech lattice and the Monster group are not formalized.
- **Corrected on 2026-11-26** after an independent statement audit; see [`ERRATA.md`](./ERRATA.md) and the [audit log](https://github.com/0thernes/0thernes-research-archive/blob/main/docs/reviews/2026-11-26-statement-audit.md).

---

## Six Topics (93 Audited Lean 4.35.0 Declarations)

| Pillar | Topic (related open problem, not addressed) | What Lean proves (`lean/OctonionicaProofs/`) | Cross-checks outside Lean (`native/`, `scripts/`) |
|---|---|---|---|
| **I** | Octonions $\mathbb{O}(\mathbb{Z})$ & Sedenions $\mathbb{S}(\mathbb{Z})$ (`QM-020`) | Degen–Graves 8-square composition law, the three Moufang identities for all $x,y,z$, non-associativity $[e_1,e_2,e_3]=-2e_6$, explicit sedenion zero divisor $(e_1+e_{10})(e_3+e_{14})=0$ and its nonzero integer rescalings, refutation of the 16-square law | Exact BigInt/i128/Python cross-check + 2,400 property trials |
| **II** | 7D Cross Product & $S^6$ (`XGEOM-031`, `GR-057`) | 7D Lagrange norm, totally skew 3-form $\varphi$, Malcev–Jacobi associator defect $2J(u,v,w)=-3\operatorname{Im}([u,v,w]_{\mathbb{O}})$, two explicit non-commuting derivations of $\mathbb{O}(\mathbb{Z})$, nearly Kähler identity $(\nabla_X J)X=0$, and the integer identity $\|N(p;X,Y)\|^2 = 16\|p\|^6(\|X\|^2\|Y\|^2-\langle X,Y\rangle^2)-16\|p\|^4\langle J_p X, Y\rangle^2$ for a cleared-denominator Nijenhuis expression over $\mathbb{Z}^7$; it is $>0$ for nonzero $X,Y$ with $\langle X,Y\rangle=\langle J_pX,Y\rangle=0$. The link to the real manifold $S^6$ is not formalized. | Exact integer + 3D WebGL2 tangent-frame probe & 48 kHz AudioWorklet sonification |
| **III** | 27D Albert Algebra $J_3(\mathbb{O})$ (`QM-020`) | Commutativity, Freudenthal quadratic adjoint $X\circ_2 X^\#=2\det(X)I_3$, cubic Cayley–Hamilton identity for all $X$, rank-one elements $P(u,v)$ with $P^\#=0$, $\det P=0$ and $P^2=\operatorname{Tr}(P)P$ ($P/\operatorname{Tr}P$ is idempotent over $\mathbb{Q}$; the $\mathbb{OP}^2$ parametrization is not formalized), Jordan identity checked on one explicit pair | Safe Rust + Node + Python 27-coordinate exact verification |
| **IV** | $E_8$, Golay $[24,12,8]$, Leech & Ramanujan $\tau$ (`ALG-058`, `NT-028`) | $2E_8$ additive closure & `normSq % 8 = 0`, $\det = 1$ for the stated Cartan matrix (not linked to $2E_8$ by a theorem), closed-form root count $4\binom{8}{2}+2^7=240$ (lattice enumeration not formalized), exhaustive 4,096-codeword Golay weight enumerator $(1,759,2576,759,1,0)$, arithmetic check $128\cdot 759+24\cdot 4096+4\cdot 276=196{,}560$ and $196{,}560+324=196{,}884$ using the kernel-computed octad count (Leech lattice and Monster not formalized), $1728\mid E_4^3-E_6^2$ up to $q^{20}$, $\tau(n)\equiv\sigma_{11}(n)$ `mod 691`, four Hecke instances, and $\tau(n)\neq 0$ for $1\le n\le 20$ | Rust exact $\tau(n)$ `mod 691` and $\tau(n)\neq 0$ for $1\le n\le 120$, Deligne bound for primes $p\le 113$ (sanity checks; published verification of Lehmer's conjecture goes far beyond) |
| **V** | Fibonacci Anyons (`ALG-065`, `CM-011`) | Exact $\mathbb{Z}[\phi]\hookrightarrow\mathbb{Z}[\zeta_{10}]$ embedding, $F^2=I$, five hand-reduced pentagon component equations checked as scalar identities in $\mathbb{Z}[\phi]$ ($F$ does not occur in that statement), both hexagon equations in the chosen gauge, braid relation $\sigma_1\sigma_2\sigma_1=\sigma_2\sigma_1\sigma_2$, and $(\sigma_1\sigma_2^{-1})^k \neq I_2$ for every $k \ge 1$ | Exact cyclotomic $O(k)$ matrix powers & Bloch/SU(2) density visualization |
| **VI** | Markov Triples (`NT-083`) | Vieta strict positive descent, $3\nmid m$, positive `mod 4` classification (residues $(1,1,1)$ or a permutation of $(2,1,1)$), Fibonacci & Pell branches for all $k$, shared-maximum divisor relation $z\mid(x_1y_2-x_2y_1)(x_1y_2+x_2y_1)$ (a necessary condition that does not imply uniqueness), and the elementary inequality $0<9m^2-4<9m^2$ (named `markov_hurwitz_lagrange_barrier`; Hurwitz's $\sqrt{5}$ theorem and the Lagrange spectrum are not formalized) | Rust BFS: 231 triples with maximum $\le 10^{15}$, all maxima distinct (bounded check, far below published verification ranges) |

---

## Quickstart

All core verification stacks require **zero external runtime dependencies** (Node.js 22+, Python 3.11+, stable Rust, and Lean 4.35.0):

```bash
# 1. Node.js full verification suite (11 core + Rust diff + 2,400 properties + 8/8 mutants + golden + 7 STRIDE/EIO HTTP tests)
npm run verify:all

# 2. Safe native Rust oracle (#![forbid(unsafe_code)]), Clippy (-D warnings), full audit & 512 fuzz cases
cd native && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512 && cd ..

# 3. Exact Python falsifier, SHA-256 checksums, verbatim README axiom guard, and dual timestamps (.tsr + .ots)
python3 scripts/verify_exact.py --check-checksums
python3 scripts/check_readme_axioms.py
python3 scripts/stamp_timestamps.py --verify

# 4. Zero-Mathlib Lean 4.35.0 build, 93-declaration axiom audit, and 6-kernel comparator on the 8 Palomar targets
cd lean && lake build && lake env lean VerifyAxioms.lean && lake comparator --config comparator.json --paranoid && cd ..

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

Audited automatically by [`lean/VerifyAxioms.lean`](./lean/VerifyAxioms.lean) (`results/lean_axioms.txt`) and guarded verbatim by [`scripts/check_readme_axioms.py`](./scripts/check_readme_axioms.py). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms across all 93 audited declarations (all 8 Palomar comparator contracts below):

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

## Pre-Registered Confirmatory Statistics & Performance Budgets

- **Confirmatory 20-Seed Paired Study (`scripts/stats_eval.mjs` -> `results/stats_eval.json`, locked in [`docs/preregistration.md`](./docs/preregistration.md)):** All 4 pre-registered hypotheses (`H1`–`H4`) confirmed with exact $2^{20} = 1{,}048{,}576$ paired sign-flip permutation $p_{\text{raw}} = 9.537\times 10^{-7}$, Holm–Bonferroni $p_{\text{Holm}} = 3.815\times 10^{-6} < 0.01$, Cliff's $\delta = 1.0000$, and Hedges' $g \in [4.17, 25.62]$.
- **Hardware-Tagged Kernel Benchmarks (`scripts/bench.mjs` -> `results/benchmarks.json`, [`docs/benchmarks.md`](./docs/benchmarks.md)):** 5/5 computational kernels pass well inside their latency budgets (`6.385/10`, `0.961/8`, `0.205/10`, `0.079/4`, `0.065/8` ms).

---

## Limitations

Full epistemic boundaries are documented in [`LIMITATIONS.md`](./LIMITATIONS.md), [`CLAIMS.md`](./CLAIMS.md), [`docs/statement-fidelity.md`](./docs/statement-fidelity.md), and [`docs/MEGA_ATLAS_CROSSCHECK.md`](./docs/MEGA_ATLAS_CROSSCHECK.md):

1. **Zero overarching open conjectures claimed solved (`0 / 1,900` in `0thernes/unsolved-problems-mega-atlas`):**
   - Pillar II proves an integer polynomial identity for a cleared-denominator expression of the Nijenhuis tensor. Its identification with the Nijenhuis tensor of the octonionic almost complex structure on the real $S^6$ is an informal step outside Lean. Non-integrability of that structure is classical (Eckmann–Frölicher; Ehresmann–Libermann, 1951). Whether $S^6$ admits *any* integrable complex structure (`XGEOM-031`) remains **OPEN** and is not addressed.
   - Pillar IV checks $\tau(n) \neq 0$ for $1 \le n \le 20$ in Lean and $1 \le n \le 120$ in Rust. These are sanity checks far below published computational verification; Lehmer's conjecture for all $n \ge 1$ (`NT-028`) remains **OPEN**.
   - Pillar VI proves Vieta descent, the congruences $3\nmid m$ and the positive `mod 4` classification, and a shared-maximum divisor relation, and checks uniqueness for the 231 triples with maximum $\le 10^{15}$ in Rust (far below published ranges). The Markov uniqueness conjecture (`NT-083`) remains **OPEN**.
   - Physical M-theory / $G_2$-holonomy compactifications (`GR-057`), exceptional quantum mechanics (`QM-020`), Monstrous Moonshine vertex-operator representations (`ALG-058`), and physical fractional quantum Hall / anyon hardware realizations (`CM-011`) are outside the formal scope.
2. **Preprint status & AI disclosure:** This repository and manuscript are an independent research preprint (not externally peer reviewed; no external DOI or arXiv ID is claimed prior to confirmation), produced with transparent AI assistance under human architectural direction and verified by independent formal proof kernels and exact computational oracles.

---

## Maintenance Status

- **Status:** `active` — actively maintained by Alexander Stephen Donahue (`@0thernes`).
- **Cryptographic Provenance:** Tracked files normalized to canonical LF, hashed in [`CHECKSUMS.sha256`](./CHECKSUMS.sha256), dual-timestamped via DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`) and multi-calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`), and attested via GitHub SLSA Build Provenance on CI and Releases.
- **License:** Code under [Apache-2.0](./LICENSE); manuscript and documentation under [CC-BY-4.0](./LICENSE-DOCS) (see [`REUSE.toml`](./REUSE.toml) and [`NOTICE`](./NOTICE)).
