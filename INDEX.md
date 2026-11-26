# Master Repository Index (`INDEX.md`)

| Path | Role |
|---|---|
| `README.md`, `SUMMARY.md`, `CLAIMS.md`, `LIMITATIONS.md`, `VERIFICATION.md`, `REPLICATION.md` | Top-level overview, claim matrix, honest scope, audit ledger, and clean-room reproduction |
| `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `.cursor/rules/build-standard.mdc`, `llms.txt`, `llms-full.txt` | AI-agent and maintainer entry points & context maps |
| `lean/OctonionicaProofs/Spec.lean` | Zero-Mathlib Lean 4.35.0 pure definitions for all 6 pillars |
| `lean/OctonionicaProofs/OctonionsSedenions.lean` | Pillar I: Fano Octonions $\OO(\ZZ)$, Degen–Graves, 3 Moufang laws, Sedenion zero-divisor collapse |
| `lean/OctonionicaProofs/G2AndS6Nijenhuis.lean` | Pillar II: 7D cross product, Malcev–Jacobi, $\mathfrak{g}_2$ derivations, universal $S^6$ Nijenhuis obstruction |
| `lean/OctonionicaProofs/AlbertJordan.lean` | Pillar III: 27D Albert Jordan algebra $J_3(\OO)$, Freudenthal adjoint, Cubic Cayley–Hamilton, $\OP^2$ |
| `lean/OctonionicaProofs/E8GolayMoonshine.lean` | Pillar IV: $E_8$ even unimodular lattice, 240 roots, Golay $[24,12,8]$, Leech `196,560`, Ramanujan $\tau(n)$ |
| `lean/OctonionicaProofs/FibonacciAnyons.lean` | Pillar V: Fibonacci anyons over $\ZZ[\phi]\hookrightarrow\ZZ[\zeta_{10}]$, Pentagon, Hexagons, $B_3$, infinite order |
| `lean/OctonionicaProofs/MarkovTree.lean` | Pillar VI: Markov cubic tree, Vieta descent, mod 3 & mod 4 classification, Fibonacci/Pell branches, divisor obstruction |
| `lean/OctonionicaProofs/{NonVacuity,AdversarialTests}.lean` | 7 concrete witnesses and 7 false-variant refutations |
| `lean/{Challenge,Solution,PalomarChallenge,PalomarSolution,VerifyAxioms}.lean`, `lean/{comparator.json,formalization.yaml}` | Palomar 6-kernel comparator contracts and exhaustive `#print axioms` audit |
| `native/src/{lib,main}.rs`, `native/Cargo.{toml,lock}` | Safe Rust differential oracle (`#![forbid(unsafe_code)]`), Markov $\le 10^{15}$, $\tau(1..120)$, 512 fuzzer |
| `src/engine/octonionica-core.js`, `server.mjs`, `src/web/*` | Zero-dep ES module engine, STRIDE loopback server, 6-mode 3D WebGL2 + 48 kHz AudioWorklet Observatory |
| `test/{verify,properties,mutants,golden,server}.mjs`, `examples/*` | Core, 2,400 property, 8/8 mutation, golden snapshot, 7/7 server security tests, and 3 executable examples |
| `scripts/*` | Exact Python falsifier, 20-seed stats, benchmarks, vector figures, Crossref auditor, Tectonic packager, manifests, dual timestamps, pages builder, Build Standard auditor |
| `paper/{main.tex,refs.bib,figures/*.pdf}`, `dist/*` | Preprint source, 29 live Crossref-verified DOIs, 5 vector figures, frozen PDF, and standalone arXiv tarball |
| `data/*`, `results/*`, `CHECKSUMS.sha256{,.tsr,.ots}` | Verified datasets, audit outputs, LF SHA-256 manifest, DigiCert RFC 3161 `.tsr`, Bitcoin OpenTimestamps `.ots` |
| `docs/*` | Architecture, ADRs 0001–0004, benchmarks, preregistration, statement fidelity, threat model, operations, FAQ, glossary, run log, Mega-Atlas cross-check, 3-cycle hardening review |
