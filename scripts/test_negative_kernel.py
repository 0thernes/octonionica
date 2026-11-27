#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Live Negative Kernel Tamper-Rejection Suite (Playbook v1.3 Item 12).
Verifies mechanically that the Lean 4.35.0 kernel and our axiom auditor REJECT:
  1. A false mathematical statement (claiming octonion multiplication is associative),
  2. A proof smuggled via `sorry` (must expose `sorryAx`),
  3. A proof smuggled via `native_decide` (must expose `_native` / `ofReduceBool` / `trustCompiler`),
  4. A proof smuggled via a custom `axiom` (must expose the custom axiom outside the 3 standard axioms).
"""

from __future__ import annotations

import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"


def find_lake() -> str:
    for cand in (
        shutil.which("lake"),
        str(pathlib.Path.home() / ".elan" / "bin" / "lake.exe"),
        str(pathlib.Path.home() / ".elan" / "bin" / "lake"),
    ):
        if cand and pathlib.Path(cand).exists():
            return cand
    raise FileNotFoundError("lake executable not found on PATH or ~/.elan/bin")


def run_lean_snippet(lake: str, snippet: str) -> subprocess.CompletedProcess[str]:
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", encoding="utf-8", delete=False) as tf:
        tf.write(snippet)
        tmp_path = pathlib.Path(tf.name)
    try:
        return subprocess.run(
            [lake, "env", "lean", str(tmp_path)],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> int:
    lake = find_lake()

    # Attack 1: False octonion associativity claim MUST be rejected by Lean 4 kernel
    false_claim = """module
public import OctonionicaProofs.Spec
open Octonionica.Spec
theorem false_oct_assoc :
    Oct.mul (Oct.mul (Oct.basis 1) (Oct.basis 2)) (Oct.basis 3) =
    Oct.mul (Oct.basis 1) (Oct.mul (Oct.basis 2) (Oct.basis 3)) := by
  decide
"""
    p1 = run_lean_snippet(lake, false_claim)
    if p1.returncode == 0:
        print("FAIL: Lean kernel accepted false octonion associativity claim!", file=sys.stderr)
        return 1
    print("PASS [Neg-1]: Lean 4.35 kernel rejected false octonion associativity claim (exit != 0).")

    # Attack 2: Sorry smuggling MUST emit sorryAx in #print axioms
    sorry_smuggle = """module
public import OctonionicaProofs.Spec
theorem smuggled_sorry : False := by sorry
#print axioms smuggled_sorry
"""
    p2 = run_lean_snippet(lake, sorry_smuggle)
    out2 = (p2.stdout or "") + "\n" + (p2.stderr or "")
    if "sorryAx" not in out2:
        print(f"FAIL: sorry smuggling did not expose sorryAx:\n{out2}", file=sys.stderr)
        return 1
    print("PASS [Neg-2]: #print axioms exposed `sorryAx` on tampered sorry proof.")

    # Attack 3: native_decide smuggling MUST expose a non-standard `_native` / `ofReduceBool` / `trustCompiler` axiom
    native_smuggle = """module
public import OctonionicaProofs.Spec
theorem smuggled_native : 1 + 1 = 2 := by native_decide
#print axioms smuggled_native
"""
    p3 = run_lean_snippet(lake, native_smuggle)
    out3 = (p3.stdout or "") + "\n" + (p3.stderr or "")
    has_native_ax = any(tok in out3 for tok in ("_native", "ofReduceBool", "trustCompiler"))
    if not has_native_ax:
        print(f"FAIL: native_decide smuggling did not expose a non-standard compiler axiom (exit={p3.returncode}):\n{out3}", file=sys.stderr)
        return 1
    print("PASS [Neg-3]: Lean 4.35 kernel exposed non-standard `_native`/compiler axiom on native_decide.")

    # Attack 4: Custom axiom smuggling MUST be exposed outside [propext, Classical.choice, Quot.sound]
    custom_ax_smuggle = """module
public import OctonionicaProofs.Spec
axiom bogus_unproved_ax : 1 = 2
theorem smuggled_custom : 1 = 2 := bogus_unproved_ax
#print axioms smuggled_custom
"""
    p4 = run_lean_snippet(lake, custom_ax_smuggle)
    out4 = (p4.stdout or "") + "\n" + (p4.stderr or "")
    if p4.returncode != 0 or "bogus_unproved_ax" not in out4:
        print(f"FAIL: custom axiom smuggling did not expose bogus_unproved_ax:\n{out4}", file=sys.stderr)
        return 1
    print("PASS [Neg-4]: #print axioms exposed smuggled custom axiom `bogus_unproved_ax` outside the 3 standard axioms.")

    print("PASS: All 4 live negative kernel tamper-rejection tests succeeded.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
