# Errata, Statement-Audit Resolutions, and Withdrawal Policy (`ERRATA.md`)

## `v1.3.0` Six Major Zero-Mathlib Lean Closures (M5–M10) & Round-4 Hardening (`2026-11-27`)

Release **`v1.3.0`** closed six more classical formalization targets directly in zero-Mathlib Lean 4.35.0 (all wired into Palomar targets `T1`/`T2`/`T4`/`T5`/`T6`/`T7`, expanding `VerifyAxioms.lean` to **147 explicit `#print axioms`** + **973-declaration exhaustive `Lean.collectAxioms` sweep**, 0 warnings under `lake build --wfail`, 0 forbidden axioms) and resolved all Round-4 forensic findings (`R4-01`–`R4-14`, full 10-class taxonomy log in `docs/reviews/2026-11-26-hardening-cycles.md`):

| Previously Scoped / Audit Item | `v1.3.0` Resolution | Status |
|---|---|---|
| Sedenion zero-divisor family only proved scalar rescalings (`v1.0.0`–`v1.2.0`) | Proved exact unimodular rank-4 $\mathbb{Z}$-basis bijection `sedenion_annihilator_iff_unique_basis4` establishing $\ker(L_{e_1+e_{10}}) \cong \mathbb{Z}^4$ (wired into `T1`) | **CLOSED IN LEAN** |
| Algebraic Harvey–Lawson $G_2$ calibration, Lie Jacobi, Cartan rank-2 pair & compact Killing trace unformalized (`v1.2.0`) | Proved `phi3_harvey_lawson_calibration_identity`, `phi3_comass_one_calibration`, `g2_deriv_bracket_jacobi`, `g2_cartan_rank2_commuting` (0 axioms), and `g2_trace_form_negative_definite` (wired into `T2`; smooth $d\varphi=0$ remains outside scope) | **CLOSED IN LEAN (algebraic)** |
| Leech 196,560 minimal-vector cardinality was an arithmetic sum (`omega`), not a bijection on `IsInLeech24` (`v1.2.0`) | Proved genuine constructive two-sided bijection `leech24_minimal_shell_card_196560` (`Fin 196560 ≃ LeechMinVec`) directly on Conway's actual 24D Leech lattice with zero `native_decide` (wired into `T4`), plus 4th perturbed-definition refutation `refute_perturbed_leech24_without_sum_mod8` in `T7` (Monster & $j$-function remain unformalized) | **CLOSED IN LEAN (Leech 196,560 bijection)** |
| Ramanujan $\tau(1..20)$ only checked 4 Hecke instances & no Deligne prime bounds in Lean (`v1.2.0`) | Proved `ramanujan_tau_hecke_and_deligne_20` covering all coprime Hecke relations $mn \le 20$, all prime-power recurrences ($4,8,16,9$), and exact integer Deligne bounds $\tau(p)^2 \le 4 p^{11}$ for all 8 primes $p \le 19$ (wired into `T4`) | **CLOSED IN LEAN** |
| Fibonacci braiding unitarity unformalized in Lean (`v1.2.0`) | Proved `cyc10_conj_involution_hom`, `fib_braid_generators_unitary` (0 axioms), and `fib_wordW_pow_unitary` establishing exact algebraic $U(2)$ Hermitian unitarity $M^* H M = H$ for all generators and every $W^k$ (wired into `T5`) | **CLOSED IN LEAN** |
| Markov tree lacked root reachability, pairwise coprimality, singular triples, Markoff binary forms & exact Hurwitz $\sqrt{5}$ barrier (`v1.2.0`) | Proved `markov_reaches_root_111`, `markov_pairwise_coprime`, `markov_singular_triples`, `markov_binary_form_discriminant` ($\operatorname{disc}=9z^2-4$), and `hurwitz_golden_norm_barrier` ($|(2p-q)^2 - 5q^2| \ge 4$ for all $(p,q)\neq(0,0)$, wired into `T6`; general Lagrange spectrum beyond $\sqrt{5}$ remains outside scope) | **CLOSED IN LEAN** |
| `R4-01`..`R4-14` (heuristic $E_8$ Petrie projection, Rust `tau(0)` panic + float Deligne, `build_pages.mjs` silent axiom fallback, `s6_nijenhuis` phase offset, AudioWorklet clicks, `check_citations.py` `updated-by`/URL checks, Python char-literal scan, `definition_names: []` wording) | Replaced $E_8$ projection with true exact 8×30 bipartite Coxeter–Petrie eigenvector in Node/WebGL/Fig 3(a); fixed Rust `tau(0)` & exact `i128` Deligne (8/8 tests); hard-failed `build_pages.mjs` on missing axioms; added `RangeError` guards & 12/12 mutants; fixed `s6_nijenhuis` phase, HiDPI & `webglcontextlost`, AudioWorklet slewing & `server.mjs` `SIGINT`/`SIGTERM`; added Harvey–Lawson (1982) + `updated-by`/URL checks (30/30 DOIs + 2/2 URLs); upgraded CI to `lake build --wfail` + `stats_eval.mjs --check`; corrected `definition_names: []` wording | **FIXED** |

---

## `v1.2.0` Major Lean Formalization & Round-3 Hardening Closures (`2026-11-27`)

Release **`v1.2.0`** closed four of the deepest previously unformalized classical theorems directly in zero-Mathlib Lean 4.35.0 (all wired into Palomar targets `T2`/`T3`/`T4`, expanding `VerifyAxioms.lean` to **128 explicit `#print axioms`** + **875-declaration exhaustive `Lean.collectAxioms` sweep** with `0` forbidden axioms, plus full-project `lake check --paranoid` in CI) and resolved all 13 Round-3 audit findings (`R3-01`–`R3-13`, full log in `docs/reviews/2026-11-26-hardening-cycles.md`):

| Previously Scoped / Audit Item | `v1.2.0` Resolution | Status |
|---|---|---|
| `g2 = Der(O)` & `dim g2 = 14` unformalized (`v1.0.0`/`v1.1.0`) | Proved full unimodular rank-14 $\mathbb{Z}$-basis characterization `g2_deriv_iff_unique_basis14_comb`, linear independence `g2_basis14_linear_independent`, universal Lie bracket closure `g2_deriv_bracket_closed`, and universal infinitesimal $\varphi$-invariance `g2_deriv_preserves_phi3` (wired into `T2`) | **CLOSED IN LEAN** |
| Universal 27D Albert Jordan identity & Peirce primitivity unformalized (`v1.0.0`/`v1.1.0`) | Proved universal 27D Jordan identity `albert_universal_jordan_identity` for all `X, Y : Albert` and universal Peirce primitivity `albert_op2_peirce_primitivity` for all rank-1 elements `P(u, v)` and all `X : Albert` (wired into `T3`) | **CLOSED IN LEAN** |
| `twoE8Basis` lacked spanning/uniqueness bijection; Ramanujan $\tau$ lacked Euler-product equality (`v1.1.0`) | Proved exact $\mathbb{Z}$-basis bijection `two_e8_basis_spans_uniquely` and exact equality `ramanujan_tau_eq_euler_product_20` between `(E_4^3 - E_6^2)/1728` and `q * ∏(1 - q^m)^24` through $q^{20}$ (wired into `T4`) | **CLOSED IN LEAN** |
| Actual 24D Conway Leech lattice $\sqrt{8}\,\Lambda_{24}$ unformalized (`v1.0.0`/`v1.1.0`) | Formalized `IsInLeech24` via Golay parity-check equivalence and proved additive closure (`leech24_closed_add`), negation closure (`leech24_closed_neg`), evenness mod 16 (`leech24_even_norm_mod16`), rootlessness `≥ 32` (`leech24_no_roots`), complete 3-shape minimal-shell classification (`leech24_minimal_shell_three_shapes`), and concrete witnesses (`leech24_minimal_witnesses`; Monster & $j$-function remain explicitly unformalized) | **CLOSED IN LEAN (Leech $\sqrt{8}\,\Lambda_{24}$)** |
| `R3-01`..`R3-13` (bootstrap `B=4000` vs prose `5000`, silent X.509 downgrade, CSP `'unsafe-inline'`, symlink escape, 4th negative custom-axiom attack, missing `DEVIATIONS.md` & `literature-search.md`, hardcoded blueprint SVG counts) | Fixed across `stats_eval.mjs` (`octonionica-stats-v3`, `B=5000`, `preregistration_sha256`, power analysis), `stamp_timestamps.py` (hard X.509 `AssertionError`), `server.mjs` + `test/server.mjs` (strict `style-src 'self'` + `realpathSync` jail 8/8), `build_pages.mjs` (external `blueprint.css` + dynamic counts), `test_negative_kernel.py` (4/4 incl. custom axiom), `docs/DEVIATIONS.md`, `docs/literature-search.md`, and `ci.yml` (`lake check --paranoid` + pinned deps) | **FIXED** |

---

## `v1.1.0` Resolutions of the 2026-11-26 Statement Audit (`2026-11-26`)

Release **`v1.1.0`** resolves every preprint, bibliography, docstring, and formal-code finding from the 2026-11-26 independent statement audit (preserved verbatim below for full historical traceability), plus 19 additional Round-2 methodological, schema, cryptographic, and accessibility findings (`docs/reviews/2026-11-26-hardening-cycles.md`):

| Audit Item from `v1.0.0` | `v1.1.0` Resolution | Status |
|---|---|---|
| Paper title & abstract omitted that all results are classical | Rewritten in `paper/main.tex` (v1.1.0) + `docs/media/social-preview.svg`: explicitly states all formalized statements are classical, credits original sources and prior formalizations (Isabelle AFP *Octonions* 2018; *Sphere-Packing-Lean*) | **FIXED** |
| `golay1958` cited penny-weighing note; `serre1973` cited Ch. 6 | Replaced in `paper/refs.bib` with `golay1949` (`10.1109/JRPROC.1949.233620`) and `serre1973` Ch. 7 *Modular Forms* (`10.1007/978-1-4684-9884-4_7`); added Eckmann–Frölicher (1951), Ehresmann–Libermann (1951), Frobenius (1913), Koutsoukou-Argyraki (2018), *Sphere-Packing-Lean*; upgraded `scripts/check_citations.py` to enforce year + title/container consistency | **FIXED** |
| `e8_kissing_number_240` did not link to `IsInTwoE8` / `normSq` | Added `two_e8_minimal_shell_exact_240` in `E8GolayMoonshine.lean` (and target `T4`) proving `twoE8MinimalShell.length = 240`, `Nodup`, and `∀ x, x ∈ twoE8MinimalShell ↔ (IsInTwoE8 x ∧ Oct.normSq x = 8)` | **FIXED IN LEAN** |
| `e8Cartan` not linked to a basis of `2E8` | Added `two_e8_basis_gram_eq_cartan` in `E8GolayMoonshine.lean` (and target `T4`) proving 8 explicit basis vectors satisfy `IsInTwoE8 v ∧ Oct.normSq v = 8`, `twoE8BasisGram = 4 * e8Cartan`, and `det = 1` | **FIXED IN LEAN** |
| `fib_mac_lane_pentagon_exact` did not mention `fibF` | Added `fib_mac_lane_pentagon_matrix` (0 axioms, in target `T5`) proving the direct $3\times 3$ matrix Mac Lane pentagon equation built directly from `fibF` | **FIXED IN LEAN** |
| Target `T2` omitted positivity hypotheses; Target `T6` omitted full `mod 4` classification | Added `s6_nijenhuis_nowhere_zero_on_complex_ortho` into `T2` and full `markov_positive_mod4_classification` into `T6` so all 6 kernels check both | **FIXED IN LEAN** |
| `AdversarialTests.lean` lacked perturbed-definition tests | Added 3 zero-axiom perturbed-definition refutations (`refute_perturbed_fano_degen_graves`, `refute_perturbed_twoE8_without_mod4`, `refute_perturbed_fibF_involution_and_pentagon`) in `AdversarialTests.lean` and target `T7` | **FIXED IN LEAN** |
| Lean docstrings overstated calibration, `g2 = Der(O)`, `OP^2`, Jordan witness, Hurwitz, Leech/Moonshine, sedenion family | Reworded all flagged docstrings across `Spec.lean`, `OctonionsSedenions.lean`, `G2AndS6Nijenhuis.lean`, `AlbertJordan.lean`, `E8GolayMoonshine.lean`, `FibonacciAnyons.lean`, `MarkovTree.lean`, and aligned `paper/main.tex` | **FIXED** |
| `stats_eval.mjs` used cube-normalized vectors instead of Haar-uniform sampling & lacked true-null control | Replaced with Box–Muller isotropic Gaussian Haar sampling (`stats-v2`: `H1` Haar sedenion `0.1410`, `H2` `[10.613, 10.836]` bracketing exact $\frac{32}{3}$), two-arm stochastic `H4`, and calibrated true-null `H0_null` ($p=0.1830$) | **FIXED** |
| Remaining intentionally unformalized scope (`S^6` smooth manifold, Leech lattice/Monster, Hurwitz–Lagrange spectrum, universal Albert Jordan identity, `OP^2` parametrization, `definition_names: []` in `comparator.json`) | Explicitly bounded and documented across `paper/main.tex`, `README.md`, `CLAIMS.md`, `LIMITATIONS.md`, `docs/statement-fidelity.md`, `lean/formalization.yaml`, and `docs/adr/0002-six-kernel-comparator.md` | **EXPLICITLY SCOPED** |

---

## Historical Record: 2026-11-26 Statement Audit of `v1.0.0` (Commit `e4a7f2e`)

An independent statement audit of commit `e4a7f2e` (audit log: <https://github.com/0thernes/0thernes-research-archive/blob/main/docs/reviews/2026-11-26-statement-audit.md>) rebuilt the Lean development (build passes; axioms only `propext`, `Classical.choice`, `Quot.sound`) and compared every public claim with the Lean statements. `README.md`, `CLAIMS.md`, `LIMITATIONS.md`, `CITATION.cff`, `lean/formalization.yaml`, `docs/media/social-preview.svg`, and claim pages under `docs/` were corrected on `main` (`dd28c46`, `9e9279b`, `6e4e680`), while the frozen `v1.0.0` PDF and formal code issues below were preserved here and subsequently resolved in `v1.1.0`:

### Frozen `v1.0.0` Preprint Errata (All Resolved in `v1.1.0`)

| Where (`v1.0.0`) | What was wrong in `v1.0.0` | Correction (applied in `v1.1.0`) | Affected a theorem statement? |
|---|---|---|---|
| `paper/main.tex:39` & abstract | "Six Machine-Verified ... Obstructions" read as new mathematics; no sentence said the results are classical. | Retitled to "A Zero-Mathlib Lean 4.35 Formalization of Classical Identities..."; explicitly states all formalized statements are classical. | No |
| `paper/main.tex:206`, Thm 5.1(2) | "its minimal shell contains exactly $112 + 128 = 240$ roots (`e8_kissing_number_240`)" evaluated closed forms unrelated to `IsInTwoE8`/`normSq`. | Resolved in Lean in `v1.1.0` via `two_e8_minimal_shell_exact_240` (sound + complete + `Nodup` lattice enumeration against `IsInTwoE8` and `normSq = 8`). | Yes |
| `paper/main.tex:212`, Thm 5.1 | "Leech lattice kissing number" and "Moonshine identity" were proved as natural-number arithmetic (`omega`). | Narrowed in `v1.1.0` to "arithmetic check of Conway's minimal-vector formula using the kernel-computed octad count 759; Leech lattice and Monster are not formalized". | Yes |
| `paper/main.tex:264`, Thm 7.1 | `markov_hurwitz_lagrange_barrier` is $0 < 9m^2 - 4 < 9m^2$ for $m \ge 1$ with no Markov hypothesis or Lagrange spectrum. | Narrowed in `v1.1.0` to "elementary integer inequality $0 < 9m^2 - 4 < 9m^2$; Hurwitz's theorem and Lagrange spectrum are not formalized". | Yes |
| `paper/main.tex:233`, Thm 6.1 | `fib_mac_lane_pentagon_exact` checked 5 scalar identities without `fibF`. | Resolved in Lean in `v1.1.0` via `fib_mac_lane_pentagon_matrix` (direct $3\times 3$ matrix pentagon built from `fibF`, 0 axioms). | Yes |
| Abstract line 52; Thm 3.2 | "$\|N_J\|^2 = \dots > 0$" stated without hypotheses in abstract. | Corrected in `v1.1.0`: $\ge 0$, vanishing on $\operatorname{span}\{X, J_p X\}$, and $>0$ on nonzero complex-orthogonal tangent pairs. | Yes (abstract) |
| `paper/main.tex:162, 327` | Cited Newlander–Nirenberg (converse direction) as transferring $\ZZ^7$ formula to smooth $S^6$. | Corrected in `v1.1.0`: notes smooth manifold link is unformalized and cites Eckmann–Frölicher (1951) and Ehresmann–Libermann (1951). | No |
| Abstract line 51; line 120 | "calibrated $G_2$ 3-form" and "$\mathfrak{g}_2 = \operatorname{Der}(\OO)$". | Narrowed in `v1.1.0`: totally skew 3-form $\varphi$ and two explicit non-commuting derivations of $\OO(\ZZ)$. | No |
| Abstract line 54; line 193 | "universal rank-1 primitive idempotents parameterizing $\OP^2$". | Narrowed in `v1.1.0`: unnormalized rank-one elements $P(u,v)$ with $P^\#=0, \det P=0, P\circ_2 P = 2\tr(P)P$ ($P/\tr(P)$ idempotent over $\QQ$; $\OP^2$ parametrization unformalized). | No |
| `paper/refs.bib` (`golay1958`, `serre1973`) | Wrong works cited; missing classical & prior formalization refs. | Fixed in `v1.1.0`: `golay1949`, `serre1973` Ch. 7, Eckmann–Frölicher (1951), Ehresmann–Libermann (1951), Frobenius (1913), Isabelle AFP *Octonions* (2018), *Sphere-Packing-Lean*. | No |
| Lehmer & Markov ranges | Missing comparison to published computational records. | Explicitly labeled as finite sanity checks far below published verification ranges. | No |

---

## Pre-Release Defects Caught Before `v1.0.0`

During pre-release formal verification and cross-language hardening (`docs/reviews/2026-11-26-hardening-cycles.md`), three mathematical sign/boundary defects were caught and corrected before tagging `v1.0.0`:
1. Corrected the octonion associator sign on our cyclic Fano orientation from `+2 e_6` to `-2 e_6` (`[e_1, e_2, e_3] = -2 e_6`), caught by the safe Rust differential test suite.
2. Corrected the Malcev–Jacobi associator defect sign from `+3` to `-3` (`2 J(u,v,w) = -3 Im([u,v,w]_O)`), caught by exact Python prototyping.
3. Strengthened the Markov `mod 4` theorem to require explicit positivity (`0 < x ∧ 0 < y ∧ 0 < z`) after the Lean 4.35.0 kernel exposed signed solutions such as `(-1, -1, 1)` with `-1 % 4 = 3`, upgrading the theorem to the full positive classification `(x,y,z) mod 4 ∈ {(1,1,1),(2,1,1),(1,2,1),(1,1,2)}`.

---

## Correction and Withdrawal Policy

1. **Immutable releases:** Tagged releases (`v1.0.0`, `v1.1.0`, ...) are immutable Git tags backed by Software Heritage SWHIDs and dual DigiCert RFC 3161 / Bitcoin OpenTimestamps proofs; historical errata are never erased.
2. **Transparent reporting:** Any confirmed bug, specification overstatement, citation error, or statistical issue reported via GitHub Issues or `0_0@0thernes.art` is logged here with date, scope, affected artifact, and fix commit SHA, and shipped as a new semantic version.
3. **Withdrawal threshold:** If a flaw invalidates a headline theorem or introduces an unsound axiom, a prominent withdrawal notice will be posted at the top of `README.md`, `ERRATA.md`, and the affected release notes within 72 hours, preserving full commit history for auditability.
