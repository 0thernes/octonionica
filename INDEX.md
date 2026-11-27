# Master Repository Index (`INDEX.md`)

| Path | Role |
|---|---|
| `README.md`, `SUMMARY.md`, `CLAIMS.md`, `LIMITATIONS.md`, `VERIFICATION.md`, `REPLICATION.md`, `ERRATA.md` | Top-level overview, claim matrix, honest scope, audit ledger, clean-room reproduction, and errata/withdrawal policy |
| `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `llms.txt`, `llms-full.txt` | AI-agent and maintainer entry points & context maps |
| `lean/OctonionicaProofs/Spec.lean` | Zero-Mathlib Lean 4.35.0 pure definitions for all 6 pillars (including `twoE8Basis`, `twoE8MinimalShell`, `Mat3`, `fibPent*`) |
| `lean/OctonionicaProofs/OctonionsSedenions.lean` | Pillar I: Fano integer octonions $\mathbb{O}(\mathbb{Z})$, Degen–Graves, 3 Moufang laws, sedenion zero-divisor collapse |
| `lean/OctonionicaProofs/G2AndS6Nijenhuis.lean` | Pillar II: 7D cross product, Malcev–Jacobi, 2 explicit non-commuting derivations of $\mathbb{O}(\mathbb{Z})$, integer $S^6$ Nijenhuis norm identity & positivity |
| `lean/OctonionicaProofs/AlbertJordan.lean` | Pillar III: 27D Albert algebra $J_3(\mathbb{O}(\mathbb{Z}))$, Freudenthal adjoint, cubic Cayley–Hamilton, unnormalized rank-1 elements $P(u,v)$, single-pair Jordan witness |
| `lean/OctonionicaProofs/E8GolayMoonshine.lean` | Pillar IV: $2E_8$ closure, simple root basis linked to $G_{E_8}$ (`det = 1`), sound/complete 240-vector minimal shell, 4,096-codeword Golay $[24,12,8]$, Conway arithmetic check (`196,560`/`196,884`), Ramanujan $\tau(1..20)$ |
| `lean/OctonionicaProofs/FibonacciAnyons.lean` | Pillar V: Fibonacci anyon matrices over $\mathbb{Z}[\phi]\hookrightarrow\mathbb{Z}[\zeta_{10}]$, direct $3\times 3$ matrix Mac Lane Pentagon, hexagons, $B_3$, infinite order |
| `lean/OctonionicaProofs/MarkovTree.lean` | Pillar VI: Markov cubic tree, Vieta descent, mod 3 & full positive mod 4 classification, Fibonacci/Pell branches, shared-maximum divisor relation |
| `lean/OctonionicaProofs/{NonVacuity,AdversarialTests}.lean` | 7 concrete witnesses and 10 adversarial & perturbed-definition refutations |
| `lean/{Challenge,Solution,PalomarChallenge,PalomarSolution,VerifyAxioms}.lean`, `lean/{comparator.json,formalization.yaml,lake-manifest.json}` | Palomar 6-kernel comparator contracts (`T1`–`T7` + master) and 108 explicit + 662-decl exhaustive `Lean.collectAxioms` audit |
| `native/src/{lib,main}.rs`, `native/Cargo.{toml,lock}` | Safe Rust differential oracle (`#![forbid(unsafe_code)]`), Markov $\le 10^{15}$, $\tau(1..120)$, 512 fuzzer |
| `src/engine/octonionica-core.js`, `server.mjs`, `src/web/*` | Zero-dep ES module engine, STRIDE loopback server, WCAG 2.2 AA 6-mode 3D WebGL2 (+ 2D fallback) & 48 kHz AudioWorklet Observatory |
| `test/{verify,properties,mutants,golden,server}.mjs`, `examples/*` | Core (+ mandatory Rust parity), 2,400 property, 8/8 mutation, golden snapshot, 7/7 server security tests, and 3 executable examples |
| `scripts/*` | Exact Python falsifier, live 3-attack negative kernel suite (`test_negative_kernel.py`), Draft 2020-12 integrity guard (`check_repo_integrity.py`), Box–Muller Haar 20-seed stats + `H0_null`, benchmarks, vector figures, year+title Crossref auditor, Tectonic packager, 68-file manifest, OpenSSL RFC 3161 + OTS timestamps, CSP-safe interactive blueprint builder, Build Standard auditor |
| `paper/{main.tex,refs.bib,figures/*.pdf}`, `dist/*` | Preprint v1.1.0 source, 34 bibliography entries (29 live year+title Crossref-verified DOIs + 5 historical/URL), 5 vector figures, frozen 16-page PDF, and standalone arXiv tarball (with `main.bbl`) |
| `data/*`, `results/*`, `CHECKSUMS.sha256{,.tsr,.ots}` | Verified datasets, audit outputs, 68-file LF SHA-256 manifest, OpenSSL X.509 DigiCert RFC 3161 `.tsr`, 3-calendar Bitcoin OpenTimestamps `.ots` |
| `docs/*` | Architecture, ADRs 0001–0004, benchmarks, preregistration, statement fidelity, submission packet (`docs/submission-packet.md`), threat model, operations, FAQ, glossary, run log, Mega-Atlas cross-check, two-round 3-cycle hardening review |
