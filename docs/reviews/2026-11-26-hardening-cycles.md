# Three-Cycle Forensic Hardening Review (`2026-11-26`)

This review documents all findings identified and resolved across **three complete hardening cycles** under the 10-class Build Standard v1.2.0 taxonomy (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) and Playbook v1.3 10-Pass Review Protocol.

## Cycle 1 — Structure, Syntax, Proofs, Differential Oracles, Citations & Visual PDF

| ID | Class | Location | Finding | Resolution |
|---|---|---|---|---|
| `C1-01` | `bug` | `lean/OctonionicaProofs/OctonionsSedenions.lean`, `native/src/lib.rs`, `src/web/app.js` | Associator sign for `(1,2,4),(2,3,5),(3,4,6),...` Fano orientation was initially drafted as `+2 e_6` instead of `-2 e_6` | Caught by safe Rust differential tests; corrected to `-2 e_6` across Lean, Rust, Node, Web, and Paper |
| `C1-02` | `bug` | `lean/OctonionicaProofs/G2AndS6Nijenhuis.lean` | Drafted `g2DerivA`/`g2DerivB` needed exact verification against our cyclic Fano table | Computed 14D $\mathfrak{g}_2 = \operatorname{Der}(\OO)$ nullspace in exact Python; selected two sparse non-commuting generators and proved Leibniz + `[D_A, D_B](e_3) != 0` in Lean |
| `C1-03` | `bug` | `lean/OctonionicaProofs/MarkovTree.lean`, `lean/Challenge.lean` | Unguarded `markov_no_three_mod_four` failed on signed solution `(-1, -1, 1)` (`-1 % 4 = 3`) | Caught by Lean 4.35.0 kernel; upgraded to full positive `markov_positive_mod4_classification` via Vieta descent and added explicit positivity hypotheses + sharpness remark in Paper |
| `C1-04` | `problem` | `lean/OctonionicaProofs/{OctonionsSedenions,G2AndS6Nijenhuis,FibonacciAnyons}.lean` | Degree-4 Moufang, degree-5 $S^6$ Nijenhuis, and unmemoized `Cyc10` `decide` / looping `simp` caused slow proof elaboration | Replaced with 5-line Teichmüller + $z^2$ Moufang proof, degree-3 Gray $S^6$ identity, single-pass binary-tree 4,096 Golay counter, and explicit `Cyc10` reduction lemmas |
| `C1-05` | `error` | `paper/refs.bib` | Four initial candidate DOIs mapped to unrelated articles when queried live | Rejected all unverified DOIs; curated 29 landmark DOIs and live-verified 29/29 HTTP 200 & 0 retractions via `scripts/check_citations.py` |
| `C1-06` | `issue` | `paper/figures/fig2_s6_albert.pdf`, `paper/main.tex` | Visual PDF inspection showed Figure 2(a) callout text touching the red sine-squared curve and Tables 1–2 slightly exceeding column width | Added crisp white pill box behind Figure 2(a) label and adjusted table typography to achieve 0 LaTeX warnings, 0 overfull/underfull hboxes across all 13 pages |
| `C1-07` | `error` | `native/src/lib.rs` | Rust 1.94 Clippy flagged `manual_memcpy`, `manual_is_multiple_of`, and `unused_mut`; Markov test threshold assumed >= 100 triples below $10^6$ (Zagier asymptotic gives ~35) | Fixed all 4 Clippy lints (`0` warnings under `-D warnings`) and extended Rust Markov BFS bound to $10^{15}$ (`231/231` unique triples) |

## Cycle 2 — Adversarial Red-Team, Statement Fidelity & Playbook v1.3 10-Pass Audit

| ID | Class | Location | Finding | Resolution |
|---|---|---|---|---|
| `C2-01` | `gap` | `lean/OctonionicaProofs/{NonVacuity,AdversarialTests}.lean` | Verify zero vacuous universal hypotheses and explicit false-variant refutations | Formalized 7 concrete non-vacuity witnesses and 7 adversarial refutations audited in `VerifyAxioms.lean` |
| `C2-02` | `hole` | `server.mjs`, `test/server.mjs` | Verify path traversal jail, strict CSP, method allowlist, and survival under simulated disk `EIO` | Implemented `resolveSafeFile`, strict headers, and 7/7 server security & `EIO` fault-injection tests |
| `C2-03` | `blindspot` | `CHECKSUMS.sha256`, `.gitattributes` | Windows CRLF checkouts can break Linux `sha256sum -c` checks | Enforced `* text=auto eol=lf` in `.gitattributes` and automated LF normalization inside `scripts/make_manifest.py` before hashing |
| `C2-04` | `concern` | `LIMITATIONS.md`, `docs/MEGA_ATLAS_CROSSCHECK.md`, `paper/main.tex` | Prevent any overstatement regarding open conjectures ($S^6$ exotic complex structures, Lehmer $\tau(n)$, global Markov uniqueness) | Documented explicit 4-tier epistemic boundary and honest `0 / 1,900` Mega-Atlas closure count across all public artifacts |
| `C2-05` | `dilemma` | `lean/PalomarChallenge.lean` vs. forbidden-token scan | `lake comparator` requires `sorry` in the challenge contract while all proof files must have zero `sorry` | Isolated statement-only `PalomarChallenge.lean` outside `defaultTargets` (`DEVIATIONS.md`) while `verify_exact.py` enforces 0 forbidden tokens across all 14 proof files |
| `C2-06` | `conflict` | `README.md` vs. `results/lean_axioms.txt` | Verbatim `#print axioms` block in `README.md` could drift from actual Lean output | Added automated CI guard `scripts/check_readme_axioms.py` (parsing all 93 wrapped declarations + exact Palomar block) and `diff -u` in `ci.yml` |
| `C2-07` | `conflict` | `LICENSE` | Initial template copy placed an MIT template file with unexpanded year/owner placeholders conflicting with SPDX/NOTICE/REUSE `Apache-2.0` headers | Caught by `scripts/audit-repo.sh` placeholder warning; replaced with canonical verbatim Apache License 2.0 (`Copyright 2026 Alexander Stephen Donahue`) |
| `C2-08` | `gap` | `repo.yaml` | Missing Draft 2020-12 JSON Schema required fields `description` and `year` | Added `description` and `year: 2026` to match `repo-standard.schema.json` |
| `C2-09` | `problem` | `lean/Solution.lean` | Projecting `.1` out of `leech_kissing_number_and_moonshine` triggered `whnf` evaluation of the 4,096-codeword Golay match | Rewrote `t4_e8_golay_leech_ramanujan` using `rw [hs]` + `rcases` so elaboration and kernel replay complete without unnecessary `whnf` unfolding |
| `C2-10` | `blindspot` | `.github/workflows/ci.yml`, `.gitattributes` | Ubuntu CI `lake comparator --paranoid` needs `bubblewrap` + `sysctl`, `paper-tectonic` needs `matplotlib`, Windows Bash `python3` needs fallback, and `*.ps1` had CRLF conflict | Installed `bubblewrap`, `sysctl`, `requirements.lock.txt`, cross-OS `PY` resolution in `ci.yml`, and standardized `*.ps1 text eol=lf` |

## Cycle 3 — Clean-Room Final Rebuild, Dual Timestamps & 100% Standard Compliance

- Executed full clean-room Lean 4.35.0 rebuild (`lake clean && lake build`), exhaustive `VerifyAxioms.lean` (93/93 audited declarations strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`), and multi-kernel replay (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`; plus full 6-kernel `lake comparator --config comparator.json --paranoid` inside `bubblewrap` on Ubuntu 24.04 CI).
- Executed full Rust clippy (`-D warnings`), release tests (7/7), audit (231/231 Markov uniqueness $\le 10^{15}$, Ramanujan $\tau(1..120)$), 512/512 fuzz, Node `verify:all` (11 unit, 2,400 property, 8/8 mutants, golden, 7/7 server), 3 executable examples, 20-seed stats (4/4 confirmed, $p_{\mathrm{Holm}}=3.815\times 10^{-6}$), 5/5 benchmarks, exact Python falsifier, 29/29 live Crossref citations, and clean-room Tectonic PDF + arXiv tarball rebuild.
- Generated LF-normalized `CHECKSUMS.sha256` & `MANIFEST.sha256`, minted and verified DigiCert RFC 3161 `CHECKSUMS.sha256.tsr` + 3-calendar Bitcoin OpenTimestamps `CHECKSUMS.sha256.ots`.
- Verified **100.0% (80/80, 33/33 core, 0 fail, 0 partial, 0 unknown, 0 placeholder warnings)** compliance on `scripts/audit-repo.sh` with zero forbidden attribution strings.

## Correction Note (added 2026-11-26, after the independent statement audit)

The citation results above (`C1-05` and "29/29 live Crossref citations" in Cycle 3) record what `scripts/check_citations.py` checked: all 29 DOIs in `paper/refs.bib` resolve on Crossref (HTTP 200, 0 retractions). Titles were not compared with what each entry is cited for, and two entries (`golay1958`, `serre1973`) cite the wrong work. See [`ERRATA.md`](../../ERRATA.md).
