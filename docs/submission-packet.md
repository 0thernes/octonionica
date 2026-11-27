# External Submission & Venue Readiness Packet (`docs/submission-packet.md`)

This packet summarizes **OCTONIONICA v1.3.0** readiness across neutral formal registries, archival repositories, and peer-review venues under the Defensible Independent AI Research Playbook **v1.3**.

## 1. Cryptographic & Archival Identity
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **Repository:** https://github.com/0thernes/octonionica
- **Master Vault Record:** `0TH-2026-017` in https://github.com/0thernes/0thernes-research-archive
- **Licences:** Code under `Apache-2.0` ([`LICENSE`](../LICENSE)); manuscript & documentation under `CC-BY-4.0` ([`LICENSE-DOCS`](../LICENSE-DOCS)); SPDX inventory in [`REUSE.toml`](../REUSE.toml).
- **Software Heritage SWHID (ISO/IEC 18670):** `swh:1:snp:e88bfd05763e7d75a7dd00c916c0f37bb3c675ad` (v1.2.0 snapshot; refreshed automatically on v1.3.0 release).
- **Dual Timestamps:** Hard OpenSSL X.509-verified DigiCert RFC 3161 (`CHECKSUMS.sha256.tsr`) + 3-calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`).

## 2. Venue-by-Venue Checklist (Playbook v1.3 Release Order)

| Step | Venue / Registry | Prerequisites Satisfied | Honest Status / Caveat |
|---|---|---|---|
| 1 | **Software Heritage** | Public git repository, ISO/IEC 18670 `swh:1:snp:` captured | **Live** (`swh:1:snp:e88bfd05...`, refreshed at v1.3.0) |
| 2 | **Palomar Registry** | `module` header on all 14 `.lean` files, `Challenge.lean` ($\le$ 1,000 lines & 100 KiB), `lean/comparator.json` (`definition_names: []` freezing every `Spec.lean` definition), `lean/formalization.yaml`, `lean/lake-manifest.json`, 6/6 kernels via `lake comparator --paranoid` + `lake check --paranoid` covering `T1`–`T7` + master closure & all default targets (147 explicit + 973-decl sweep incl. 4D sedenion annihilator, Harvey–Lawson algebraic $G_2$ calibration & compact rank-14 $\mathfrak{g}_2$, universal 27D Albert Jordan & Peirce primitivity, $2E_8$ basis spanning, constructive `Fin 196560 ≃ LeechMinVec` bijection on 24D Conway Leech $\sqrt{8}\Lambda_{24}$, Ramanujan Euler/Hecke/Deligne, exact $U(2)$-unitary Fibonacci braiding, Markov tree reachability/coprimality/singular/binary form + Hurwitz $\sqrt{5}$ barrier), + 4 perturbed-definition refutations + 4-attack live negative kernel suite | **Ready for 40-char SHA submission** at `submit.palomar-registry.org` |
| 3 | **GitHub + Interactive Blueprint** | Verbatim `#print axioms` in `README.md` (CI-guarded), strict-CSP (`style-src 'self'`, external `blueprint.css` + `blueprint.js`, hard-failing axiom parser) interactive SVG DAG + dynamic theorem counts at `/blueprint/`, exact 8×30 $E_8$ Coxeter–Petrie WebGL2 observatory, SLSA Build Provenance attestations | **Live** (https://0thernes.github.io/octonionica/blueprint/) |
| 4 | **Zenodo / OSF Preprints** | `CITATION.cff` validated, `ERRATA.md`, `docs/DEVIATIONS.md`, `docs/literature-search.md`, CRediT & COI statements; AI disclosure transparently states interactive LLM assistance under human direction | **Owner decision required:** evaluate Zenodo April 2026 depositor AI policy vs. OSF Preprints before minting an external DOI; no DOI is fabricated |
| 5 | **Lean Zulip / Peer Venues (JFR, ITP/CPP, JOSS)** | Apache-2.0 code licence, 100% Build Standard v1.2.0, clean zero-Mathlib helper lemmas; JOSS requires $\ge 6$ months public history | **Human-authored outreach only** (no LLM-drafted Zulip/reviewer replies) |
| 6 | **arXiv (`math.RA` / `math.DG` / `cs.LO`)** | Clean-room standalone `dist/arxiv_submission.tar.gz` verified with `main.tex`, `refs.bib` (30/30 live DOIs + 2/2 live URLs), `main.bbl`, and 5 vector PDF figures | **Awaits personal category endorser** per Jan 2026 arXiv policy |
| 7 | **Export-Control Self-Screen** | Pure published fundamental mathematical research (octonions, $G_2$, Albert $J_3(\mathbb{O})$, $E_8$, Golay, Leech $\Lambda_{24}$, Fibonacci anyon algebra, Markov tree); zero dual-use cryptographic attack/weapon payloads (15 CFR 734.8 carve-out) | **Screened — fundamental research** |

## 3. Five-Sentence Specialist Outreach Template (Human-Edited)
1. Cite the specific classical or contemporary theorem/convention formalized (e.g., Conway 1969 24D Leech lattice $\Lambda_{24}$ kissing number 196,560, Harvey–Lawson 1982 calibrated $G_2$ 3-form, or Albert 1934 / Freudenthal 1985 27D $J_3(\mathbb{O})$ Jordan algebra).
2. State the exact scoped formal result (147 audited zero-Mathlib Lean 4.35 declarations + 973-decl exhaustive sweep covering classical identities over the integers across 6 topics) and what is explicitly **not** claimed (`0/1,900` overarching open problems closed; no new mathematical theorems claimed).
3. Link the verified commit SHA, 6-kernel CI run, Software Heritage SWHID, and interactive Blueprint URL.
4. Attach the 1-page Statement Fidelity table (`docs/statement-fidelity.md`).
5. Ask one concrete technical question (e.g., convention parity or arXiv endorsement eligibility).
