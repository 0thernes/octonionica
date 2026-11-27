#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Guards verbatim parity between the #print axioms audit output in results/lean_axioms.txt
and the quoted kernel axiom verification block in README.md, while verifying all 108
explicitly audited declarations plus the exhaustive Lean.collectAxioms environment sweep
strictly use only [propext, Classical.choice, Quot.sound] (or zero axioms).
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    axioms_path = ROOT / "results" / "lean_axioms.txt"
    readme_path = ROOT / "README.md"
    if not axioms_path.exists():
        print("FAIL: results/lean_axioms.txt not found", file=sys.stderr)
        return 1
    axioms = axioms_path.read_text(encoding="utf-8")
    readme = readme_path.read_text(encoding="utf-8")
    for forbidden in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "_native"):
        if forbidden in axioms:
            print(f"FAIL: forbidden axiom {forbidden} found in results/lean_axioms.txt", file=sys.stderr)
            return 1

    collapsed = re.sub(r",\s*\n\s*", ", ", axioms)
    audited = 0
    for line in collapsed.splitlines():
        s = line.strip()
        if "depends on axioms:" in s:
            audited += 1
            used = {t.strip() for t in s.split("[", 1)[1].rsplit("]", 1)[0].split(",") if t.strip()}
            if not used.issubset(ALLOWED):
                print(f"FAIL: forbidden axioms {used - ALLOWED} in: {s}", file=sys.stderr)
                return 1
        elif "does not depend on any axioms" in s:
            audited += 1
    if audited < 108:
        print(f"FAIL: expected >= 108 audited declarations, got {audited}", file=sys.stderr)
        return 1

    if "EXHAUSTIVE_AXIOM_SWEEP_PASS:" not in axioms:
        print("FAIL: missing EXHAUSTIVE_AXIOM_SWEEP_PASS confirmation in results/lean_axioms.txt", file=sys.stderr)
        return 1

    raw_lines = axioms.splitlines()
    start_idx = next((i for i, ln in enumerate(raw_lines) if "Octonionica.Palomar." in ln), None)
    if start_idx is None:
        print("FAIL: no Octonionica.Palomar.* lines found in results/lean_axioms.txt", file=sys.stderr)
        return 1
    end_idx = next(
        (i for i in range(start_idx, len(raw_lines)) if raw_lines[i].startswith("EXHAUSTIVE_AXIOM_SWEEP_PASS:")),
        len(raw_lines),
    )
    palomar_block = "\n".join(raw_lines[start_idx:end_idx]).strip()
    if palomar_block not in readme:
        print("FAIL: README.md does not contain the exact verbatim Palomar #print axioms block!", file=sys.stderr)
        return 1

    palomar_count = sum(1 for ln in collapsed.splitlines() if "Octonionica.Palomar." in ln)
    if palomar_count != 8:
        print(f"FAIL: expected 8 Palomar declarations, got {palomar_count}", file=sys.stderr)
        return 1

    sweep_line = next(ln.strip() for ln in raw_lines if ln.startswith("EXHAUSTIVE_AXIOM_SWEEP_PASS:"))
    print(
        f"PASS: All {audited} Lean declarations strictly within {sorted(ALLOWED)}, "
        f"all {palomar_count} Palomar #print axioms lines match README.md verbatim, and {sweep_line}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
