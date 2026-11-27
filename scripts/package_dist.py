#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Compiles paper/main.tex via Tectonic with zero-warning gate, copies frozen PDF to
dist/Donahue_2026_Octonionica.pdf, packages dist/arxiv_submission.tar.gz, and
verifies clean-room standalone compilation from the tarball in a temporary directory.
"""

from __future__ import annotations

import pathlib
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
DIST_DIR = ROOT / "dist"


def find_tectonic() -> str:
    for cand in [
        shutil.which("tectonic"),
        str(pathlib.Path.home() / ".local" / "bin" / "tectonic.exe"),
        str(pathlib.Path.home() / ".local" / "bin" / "tectonic"),
    ]:
        if cand and pathlib.Path(cand).exists():
            return cand
    raise FileNotFoundError("tectonic executable not found on PATH or ~/.local/bin")


def compile_tectonic(tectonic: str, tex_file: pathlib.Path, out_dir: pathlib.Path, keep_intermediates: bool = False) -> None:
    cmd = [tectonic, "-X", "compile", str(tex_file), "--outdir", str(out_dir), "--keep-logs"]
    if keep_intermediates:
        cmd.append("--keep-intermediates")
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        print(combined, file=sys.stderr)
        raise RuntimeError(f"Tectonic failed with code {proc.returncode}")
    # Check for real LaTeX warnings / overfull / underfull / undefined refs
    bad_markers = ["Overfull \\hbox", "Underfull \\hbox", "LaTeX Warning:", "Package natbib Warning:", "Undefined control sequence"]
    issues = []
    for line in combined.splitlines():
        if any(m in line for m in bad_markers):
            issues.append(line)
    log_path = out_dir / (tex_file.stem + ".log")
    if log_path.exists():
        for line in log_path.read_text(encoding="utf-8", errors="ignore").splitlines():
            if any(m in line for m in bad_markers):
                if "rerunning" not in line.lower():
                    issues.append(line)
    if issues:
        print("WARNING/BOX ISSUES DETECTED:", file=sys.stderr)
        for it in issues[:30]:
            print(" ", it, file=sys.stderr)
        raise RuntimeError(f"Zero-warning LaTeX gate failed ({len(issues)} issues).")


def main() -> int:
    tectonic = find_tectonic()
    DIST_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        compile_tectonic(tectonic, PAPER_DIR / "main.tex", tmp, keep_intermediates=True)
        pdf_src = tmp / "main.pdf"
        pdf_dst = DIST_DIR / "Donahue_2026_Octonionica.pdf"
        shutil.copy2(pdf_src, pdf_dst)

        # Build clean arXiv tarball (main.tex, refs.bib, main.bbl if produced, figures/*.pdf)
        tar_path = DIST_DIR / "arxiv_submission.tar.gz"
        bbl_src = tmp / "main.bbl"
        with tarfile.open(tar_path, "w:gz") as tf:
            tf.add(PAPER_DIR / "main.tex", arcname="main.tex")
            tf.add(PAPER_DIR / "refs.bib", arcname="refs.bib")
            if bbl_src.exists():
                tf.add(bbl_src, arcname="main.bbl")
            for fig in sorted((PAPER_DIR / "figures").glob("*.pdf")):
                tf.add(fig, arcname=f"figures/{fig.name}")

        # Clean-room standalone rebuild from tarball
        unpack_dir = tmp / "arxiv_unpack"
        unpack_dir.mkdir()
        with tarfile.open(tar_path, "r:gz") as tf:
            tf.extractall(unpack_dir, filter="data")
        compile_tectonic(tectonic, unpack_dir / "main.tex", unpack_dir)
        assert (unpack_dir / "main.pdf").exists()

    print(f"SUCCESS: Compiled & clean-room verified {pdf_dst.name} ({pdf_dst.stat().st_size} bytes) and {tar_path.name} ({tar_path.stat().st_size} bytes).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
