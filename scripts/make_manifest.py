#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Generates deterministic datasets in data/, normalizes tracked text files to canonical LF,
and writes SHA-256 manifests (data/MANIFEST.sha256, MANIFEST.sha256, CHECKSUMS.sha256).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

LF_EXTS = {
    ".lean", ".toml", ".json", ".yaml", ".yml", ".py", ".mjs", ".js", ".rs",
    ".tex", ".bib", ".md", ".txt", ".sh", ".tsv", ".css", ".html", ".svg", ".cff", ".mdc",
}


def normalize_lf(path: pathlib.Path) -> None:
    if path.suffix.lower() not in LF_EXTS and path.name not in {"LICENSE", "LICENSE-DOCS", "NOTICE", "VERSION", "justfile", "lean-toolchain", ".gitignore", ".gitattributes", ".editorconfig", ".env.example", ".nvmrc", ".python-version"}:
        return
    raw = path.read_bytes()
    if b"\r\n" in raw:
        path.write_bytes(raw.replace(b"\r\n", b"\n"))


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_datasets() -> None:
    data_dir = ROOT / "data"
    data_dir.mkdir(parents=True, exist_ok=True)

    # 1. E8 + Golay + Ramanujan tau(1..60) dataset
    nqr0 = {0, 2, 6, 7, 8, 10}
    rows = [1 | sum(1 << (13 + j) for j in range(11))]
    for i in range(11):
        r = (1 << (i + 1)) | (1 << 12)
        for j in range(11):
            if (j - i) % 11 in nqr0:
                r |= 1 << (13 + j)
        rows.append(r)
    hist: dict[str, int] = {}
    for m in range(4096):
        c = 0
        for i in range(12):
            if (m >> i) & 1:
                c ^= rows[i]
        w = str(c.bit_count())
        hist[w] = hist.get(w, 0) + 1

    N = 60
    euler = [0] * N
    euler[0] = 1
    k = 1
    while True:
        p1, p2 = k * (3 * k - 1) // 2, k * (3 * k + 1) // 2
        if p1 >= N and p2 >= N:
            break
        s = -1 if k % 2 else 1
        if p1 < N: euler[p1] += s
        if p2 < N: euler[p2] += s
        k += 1

    def pm(a, b):
        out = [0] * N
        for i in range(N):
            if a[i]:
                for j in range(N - i):
                    out[i + j] += a[i] * b[j]
        return out

    e2 = pm(euler, euler)
    e4 = pm(e2, e2)
    e8 = pm(e4, e4)
    e16 = pm(e8, e8)
    e24 = pm(e16, e8)
    tau_rows = []
    for n in range(1, N + 1):
        s11 = sum(d ** 11 for d in range(1, n + 1) if n % d == 0)
        tau_rows.append({"n": n, "tau": str(e24[n - 1]), "mod_691_residual": (e24[n - 1] - s11) % 691})

    (data_dir / "e8_golay_ramanujan.json").write_text(
        json.dumps(
            {
                "schema": "octonionica-e8-golay-tau-v1",
                "e8_cartan_det": 1,
                "e8_kissing_number": 240,
                "e8_integer_roots": 112,
                "e8_spinor_roots": 128,
                "golay_24_12_8_weight_enumerator": hist,
                "leech_kissing_number": 196560,
                "moonshine_j_coeff": 196884,
                "ramanujan_tau_1_to_60": tau_rows,
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    # 2. Markov cubic tree table up to 10^9
    seen = {(1, 1, 1)}
    q = [(1, 1, 1)]
    while q:
        x, y, z = q.pop(0)
        for cand in [(x, z, 3 * x * z - y), (y, z, 3 * y * z - x), (x, y, 3 * x * y - z)]:
            s = tuple(sorted(cand))
            if s[2] > z and s[2] <= 10 ** 9 and s not in seen:
                seen.add(s)
                q.append(s)
    triples = sorted(seen, key=lambda t: (t[2], t[1], t[0]))
    (data_dir / "markov_tree_table.json").write_text(
        json.dumps(
            {
                "schema": "octonionica-markov-v1",
                "bound": 1000000000,
                "triples_count": len(triples),
                "uniqueness_holds": len({t[2] for t in triples}) == len(triples),
                "triples": [[int(a), int(b), int(c)] for a, b, c in triples],
            },
            indent=2,
        ) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    # data/MANIFEST.sha256
    data_files = sorted(p for p in data_dir.glob("*.json"))
    lines = [f"{sha256_file(p)}  {p.name}" for p in data_files]
    (data_dir / "MANIFEST.sha256").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def build_root_manifests() -> None:
    tracked_patterns = [
        "VERSION",
        "package.json",
        "requirements.lock.txt",
        "CITATION.cff",
        "repo.yaml",
        "README.md",
        "CLAIMS.md",
        "LIMITATIONS.md",
        "ERRATA.md",
        "docs/preregistration.md",
        "docs/DEVIATIONS.md",
        "docs/literature-search.md",
        "docs/statement-fidelity.md",
        "docs/MEGA_ATLAS_CROSSCHECK.md",
        "docs/submission-packet.md",
        "docs/reviews/2026-11-26-hardening-cycles.md",
        "lean/lean-toolchain",
        "lean/lakefile.toml",
        "lean/lake-manifest.json",
        "lean/comparator.json",
        "lean/formalization.yaml",
        "lean/OctonionicaProofs.lean",
        "lean/Challenge.lean",
        "lean/Solution.lean",
        "lean/PalomarChallenge.lean",
        "lean/PalomarSolution.lean",
        "lean/VerifyAxioms.lean",
        "native/Cargo.toml",
        "native/Cargo.lock",
        "native/src/lib.rs",
        "native/src/main.rs",
        "src/engine/octonionica-core.js",
        "src/web/index.html",
        "src/web/style.css",
        "src/web/app.js",
        "src/web/audio-worklet.js",
        "server.mjs",
        "paper/main.tex",
        "paper/refs.bib",
        "dist/Donahue_2026_Octonionica.pdf",
        "dist/arxiv_submission.tar.gz",
        "results/lean_axioms.txt",
        "results/stats_eval.json",
        "results/benchmarks.json",
        "data/e8_golay_ramanujan.json",
        "data/markov_tree_table.json",
        "data/MANIFEST.sha256",
        "test/golden/invariants.snapshot.json",
    ]
    paths: list[pathlib.Path] = []
    for rel in tracked_patterns:
        p = ROOT / rel
        if p.exists():
            paths.append(p)
    for p in sorted((ROOT / "lean" / "OctonionicaProofs").glob("*.lean")):
        paths.append(p)
    for p in sorted((ROOT / "paper" / "figures").glob("*.pdf")):
        paths.append(p)
    for p in sorted((ROOT / "scripts").glob("*.py")):
        paths.append(p)
    for p in sorted((ROOT / "scripts").glob("*.mjs")):
        paths.append(p)
    for p in sorted((ROOT / "test").glob("*.mjs")):
        paths.append(p)
    for p in sorted((ROOT / "examples").glob("*.mjs")):
        paths.append(p)

    # Deduplicate and normalize text files to LF BEFORE hashing
    uniq = sorted({p.resolve() for p in paths}, key=lambda x: x.relative_to(ROOT).as_posix())
    for p in uniq:
        normalize_lf(p)

    lines = [f"{sha256_file(p)}  {p.relative_to(ROOT).as_posix()}" for p in uniq]
    content = "\n".join(lines) + "\n"
    (ROOT / "CHECKSUMS.sha256").write_text(content, encoding="utf-8", newline="\n")
    (ROOT / "MANIFEST.sha256").write_text(content, encoding="utf-8", newline="\n")
    print(f"Wrote CHECKSUMS.sha256 & MANIFEST.sha256 ({len(lines)} LF-normalized artifacts).")


def main() -> int:
    build_datasets()
    build_root_manifests()
    return 0


if __name__ == "__main__":
    sys.exit(main())
