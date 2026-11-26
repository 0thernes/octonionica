# Errata (`ERRATA.md`)

## 2026-11-26 statement audit

An independent statement audit of commit `e4a7f2e` (audit log: <https://github.com/0thernes/0thernes-research-archive/blob/main/docs/reviews/2026-11-26-statement-audit.md>) rebuilt the Lean development (build passes; axioms only `propext`, `Classical.choice`, `Quot.sound`) and compared every public claim with the Lean statements. `README.md`, `CLAIMS.md`, `LIMITATIONS.md`, `CITATION.cff` and the claim pages under `docs/` were corrected in place. The items below sit in frozen or checksummed files (the paper source, the released PDF, and files covered by `CHECKSUMS.sha256`, which is bound by RFC 3161 and OpenTimestamps proofs) and are recorded here instead of being edited.

### Preprint (`paper/main.tex`, `paper/refs.bib`, `dist/Donahue_2026_Octonionica.pdf`)

| Where | What is wrong | Correction | Affects a theorem statement? |
|---|---|---|---|
| `paper/main.tex:39` (title) and abstract, lines 48–59 | "Six Machine-Verified ... Obstructions" reads as new mathematics; no sentence says the results are classical. | Read as: "A zero-Mathlib Lean 4 formalization of classical identities for integer octonions, $S^6$, the Albert algebra, $E_8$/Golay, Ramanujan $\tau$, Fibonacci anyons and the Markov equation". All formalized statements are classical; the contribution is the formalization. | No |
| `paper/main.tex:206`, Theorem 5.1(2); abstract line 55 | "its minimal shell contains exactly $112 + 128 = 240$ roots (`e8_kissing_number_240`)". The Lean statement evaluates closed forms that do not refer to `IsInTwoE8` or `normSq`. | Read as: "the closed-form count $4\binom{8}{2} + 2^7 = 240$; the lattice enumeration is not formalized". | Yes (Theorem 5.1(2) overstates the Lean theorem) |
| `paper/main.tex:212`, Theorem 5.1; abstract line 55; section title line 198 | "Leech lattice kissing number" and "Moonshine identity" are proved as natural-number arithmetic by `omega`; no Leech lattice, $j$-function or Monster is defined. | Read as: "arithmetic check of Conway's minimal-vector formula $128\cdot 759 + 24\cdot 4096 + 4\cdot 276 = 196{,}560$ and of $196{,}560 + 324 = 196{,}884$, using the kernel-computed octad count 759". | Yes |
| `paper/main.tex:264`, Theorem 7.1 "Hurwitz Barrier"; line 251 | The theorem is $0 < 9m^2 - 4 < 9m^2$ for integers $m \ge 1$, with no Markov hypothesis; "anchoring $L(m) \in [\sqrt5, 3)$" is not formalized. | Read as: "the elementary inequality $0 < 9m^2 - 4 < 9m^2$; Hurwitz's theorem and the Lagrange spectrum are not formalized". | Yes |
| `paper/main.tex:233`, Theorem 6.1; abstract line 56 | "all five Moore–Seiberg / Mac Lane pentagon identities ... hold". The Lean statement is five scalar identities in $\mathbb{Z}[\phi]$ in which $F$ does not occur; the reduction is by hand. | Read as: "five hand-reduced pentagon component equations, checked as scalar identities in $\mathbb{Z}[\phi]$". | Yes |
| Abstract line 52; Theorem 3.2 | "$\|N_J\|^2 = \dots > 0$" stated without hypotheses. The value is $0$ for $Y \in \operatorname{span}\{X, J_pX\}$; Lean proves positivity only for $\langle X,Y\rangle = \langle J_pX, Y\rangle = 0$ (Theorem 3.2, line 158, states this correctly). | Read as: "$\ge 0$, and $> 0$ for nonzero complex-orthogonal tangent pairs". | Yes (abstract) |
| `paper/main.tex:162` and `:327` | "proves with machine-checked certainty that the canonical ... structure on $S^6$ is nowhere integrable" via Newlander–Nirenberg. The Lean objects are hand-written integer formulas; no manifold, bracket or connection is formalized, and Newlander–Nirenberg is the converse direction. | Read as: "kernel-checked integer identity for the cleared-denominator expression of $N_J$; its identification with the Nijenhuis tensor of $S^6$ and the transfer to $\mathbb{R}^7$ are not formalized; non-integrability is classical (Eckmann–Frölicher; Ehresmann–Libermann, 1951)". | No (remark, not a theorem) |
| Abstract line 51; line 120 | "calibrated $G_2$ 3-form" and "$\mathfrak{g}_2 = \operatorname{Der}(\mathbb{O})$ derivations": only total skew-symmetry and two non-commuting derivations are proved. | Read as: "totally skew 3-form $\varphi$; two explicit non-commuting derivations of $\mathbb{O}(\mathbb{Z})$". | No |
| Abstract line 54; line 193 | "universal rank-1 primitive idempotents parameterizing $\mathbb{OP}^2$": $P(u,v)$ satisfies $P^2 = \operatorname{Tr}(P)P$, so it is not idempotent; primitivity and the parametrization are not proved. | Read as: "rank-one elements $P(u,v)$ with $P^\# = 0$ and $P^2 = \operatorname{Tr}(P)P$ ($P/\operatorname{Tr}P$ is idempotent over $\mathbb{Q}$)". | No |
| `paper/refs.bib:143–149` (`golay1958`), cited at `main.tex:65, 200` | The entry is Golay's 1958 note on the penny-weighing problem, not the construction of $\mathcal{G}_{24}$. | Cite Golay, "Notes on digital coding", *Proc. IRE* 37 (1949), 657, doi:10.1109/JRPROC.1949.233620. | No |
| `paper/refs.bib:203–209` (`serre1973`), cited at `main.tex:65` | The entry is the chapter "The Theorem on Arithmetic Progressions", cited for $\Delta(q)$. | Cite the modular-forms chapter of Serre, *A Course in Arithmetic*, or the whole book. | No |
| `paper/refs.bib` | Original sources missing: Frobenius (1913) for the Markov congruences, Eckmann–Frölicher (1951) and Ehresmann–Libermann (1951) for $S^6$, Golay (1949). Prior formalizations not cited: Isabelle AFP *Octonions* (Koutsoukou-Argyraki, 2018), Lean Sphere-Packing project ($E_8$). | Add these references. | No |
| Lehmer and Markov ranges (abstract, Sections 5 and 7) | Checked ranges are not compared with published verification, which goes many orders of magnitude further. | Add: "these are sanity checks; published verification goes much further". | No |

The released PDF `dist/Donahue_2026_Octonionica.pdf` and `dist/arxiv_submission.tar.gz` contain the same text and carry the same errata.

### Formalization metadata (`lean/formalization.yaml`, covered by `CHECKSUMS.sha256`)

| Where | What is wrong | Correction |
|---|---|---|
| `lean/formalization.yaml:7` (`project.name`) and `:64` (`sources[0].title`) | "Six Machine-Verified ... Obstructions" | "Zero-Mathlib Lean 4 formalization of classical identities ..." |
| `lean/formalization.yaml:8–32` (`project.description`) | Repeats "calibrated G2 3-form", "g2 = Der(O)", "rank-1 primitive idempotents", "240 roots = 112 + 128", "Leech kissing number", "Moonshine", "5-part Mac Lane pentagon", "infinite 2-parameter family", "Hurwitz sqrt(5) barrier". | Use the wording in `CLAIMS.md` (C2–C9a). |
| `lean/formalization.yaml:68` (`type: "original-proof"`) | All statements are known results. | Formalization of known results; cite the original sources. |
| `lean/formalization.yaml:76` (`related_formalizations: []`) | Prior formalizations exist. | List Isabelle AFP *Octonions* (2018) and Sphere-Packing-Lean. |

Corrected later on 2026-11-26: `project.name`, `project.description`, `sources[0].type` and `note`, `related_formalizations` and `status.scope` now follow this table. `sources[0].title` keeps the released paper's title, because it names that document; the title itself is listed as an erratum above. `CHECKSUMS.sha256` and `MANIFEST.sha256` were regenerated with `scripts/make_manifest.py`, and `CHECKSUMS.sha256.tsr` and `.ots` were re-minted with `scripts/stamp_timestamps.py --mint`.

### Known issues in the formal code (not yet fixed)

These do not make any Lean proof unsound; they concern names, docstrings and coverage. None was changed in this pass.

| Where | What is wrong | Correction | Affects a theorem statement? |
|---|---|---|---|
| `lean/OctonionicaProofs/Spec.lean:296–306`, `E8GolayMoonshine.lean:74–77` (`e8_kissing_number_240`) | `e8EvenRootCount` and `e8SpinorRootCount` are closed-form counts unrelated to `IsInTwoE8` and `normSq`; the name says "kissing number". | Prove `#{x ∈ {-2..2}^8 : IsInTwoE8 x ∧ normSq x = 8} = 240`, or rename. | Yes |
| `lean/OctonionicaProofs/E8GolayMoonshine.lean:95–104` (`leech_kissing_number_and_moonshine`); `lean/Challenge.lean:63–64` | Natural-number arithmetic proved by `omega`; the name implies Leech-lattice and Moonshine content. | Rename, or formalize the Leech minimal vectors. | Yes |
| `lean/OctonionicaProofs/MarkovTree.lean:395–400` (`markov_hurwitz_lagrange_barrier`) | Statement is `0 < 9m^2 - 4 < 9m^2`; no Markov hypothesis, no $\sqrt5$, no Lagrange spectrum. | Rename, or formalize the Lagrange-spectrum statement. | Yes |
| `lean/OctonionicaProofs/FibonacciAnyons.lean:102–116` (`fib_mac_lane_pentagon_exact`) | `fibF` does not occur; three of the five identities hold for any `p`. | Formalize the pentagon from `fibF`, or rename and document the hand reduction. | Yes |
| `lean/OctonionicaProofs/AlbertJordan.lean:384–395` | Docstring says the witness proves "the Exceptional Jordan Identity"; the theorem fixes one pair and uses `decide`. | Fix the docstring; the universal Jordan identity is not formalized. | No |
| `lean/OctonionicaProofs/AlbertJordan.lean:300–310` (`albert_op2_primitive_idempotent`) | Name says "primitive idempotent"; $P$ is not idempotent and primitivity is not proved. | Rename or prove the normalized statement over $\mathbb{Q}$. | No |
| `lean/OctonionicaProofs/G2AndS6Nijenhuis.lean:41, 60–75, 86`; `Spec.lean:183–184` | Docstrings and names say "calibrated", "g2 = Der(O)", "dim g2 = 14", "strictly nearly Kähler" beyond what is proved. | Reword docstrings. | No |
| `lean/OctonionicaProofs/OctonionsSedenions.lean:356–359` (`sedenion_infinite_zero_divisor_family`) | "Infinite 2-parameter family" is the integer rescalings of one pair. | Reword the docstring. | No |
| `lean/OctonionicaProofs/Spec.lean:258–268`; `E8GolayMoonshine.lean:33, 71` | No theorem relates `e8Cartan` to a basis of $2E_8$. | Add a basis of $2E_8$ and prove its Gram matrix is $4\cdot$`e8Cartan`. | No |
| `lean/Challenge.lean:37–42` (target T2) | Carries only the norm equality; positivity hypotheses are in a separate theorem. | Add the positivity statement with its hypotheses. | No |
| `lean/Challenge.lean:88–89` (target T6) | States only `x % 4 ≠ 3 ∧ y % 4 ≠ 3 ∧ z % 4 ≠ 3`; the full classification is in the closure but not a target. | Put the full classification into T6. | No |
| `lean/comparator.json` (`"definition_names": []`) | No definitions are pinned, so definition-level problems (such as `e8EvenRootCount`) are invisible to the six kernels. | Pin the reviewed definitions and add definition-perturbation tests. | No |
| `lean/OctonionicaProofs/AdversarialTests.lean:34–99` | Tests negate proved theorems instead of perturbing definitions. | Add perturbed-definition tests (Fano table, $2E_8$ predicate, $F$-matrix). | No |

## Pre-release corrections (before `v1.0.0`)

During pre-release formal verification and cross-language hardening (see `docs/reviews/2026-11-26-hardening-cycles.md`), three mathematical sign/boundary defects were caught and corrected before tagging `v1.0.0`:
1. Corrected the octonion associator sign on our cyclic Fano orientation from `+2 e_6` to `-2 e_6` (`[e_1, e_2, e_3] = -2 e_6`), caught by the safe Rust differential test suite.
2. Corrected the Malcev–Jacobi associator defect sign from `+3` to `-3` (`2 J(u,v,w) = -3 Im([u,v,w]_O)`), caught by exact Python prototyping.
3. Strengthened the Markov `mod 4` theorem to require explicit positivity (`0 < x ∧ 0 < y ∧ 0 < z`) after the Lean 4.35.0 kernel exposed signed solutions such as `(-1, -1, 1)` with `-1 % 4 = 3`, upgrading the theorem to the full positive classification `(x,y,z) mod 4 ∈ {(1,1,1),(2,1,1),(1,2,1),(1,1,2)}`.
