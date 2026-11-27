#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Comprehensive Structural, Schema, Link, Palomar, SPDX & Identity Integrity Guard.
Runs on zero-dependency Python 3.11+ (and performs full Draft 2020-12 JSON Schema
validation whenever `pyyaml` and `jsonschema` are available).
"""

from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def get_tracked_files() -> list[str]:
    try:
        out = subprocess.check_output(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard"], cwd=ROOT, text=True
        )
        return sorted({ln.strip() for ln in out.splitlines() if ln.strip() and (ROOT / ln.strip()).is_file()})
    except Exception:
        skip = {".git", ".lake", "target", "_site", ".venv", "__pycache__"}
        return sorted(
            p.relative_to(ROOT).as_posix()
            for p in ROOT.rglob("*")
            if p.is_file() and not any(s in p.parts for s in skip)
        )


def main() -> int:
    errors: list[str] = []
    tracked = get_tracked_files()
    version = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    if not re.fullmatch(r"\d+\.\d+\.\d+", version):
        errors.append(f"VERSION is not semver: {version!r}")

    # 1. Single version source synchronization (A08)
    pkg = json.loads((ROOT / "package.json").read_text(encoding="utf-8"))
    if pkg.get("version") != version:
        errors.append(f"package.json version {pkg.get('version')!r} != VERSION {version!r}")

    cargo = (ROOT / "native" / "Cargo.toml").read_text(encoding="utf-8")
    if f'version = "{version}"' not in cargo:
        errors.append(f"native/Cargo.toml missing version = \"{version}\"")

    lakefile = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
    if f'version = "{version}"' not in lakefile:
        errors.append(f"lean/lakefile.toml missing version = \"{version}\"")

    changelog = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    if not re.search(rf"^## \[{re.escape(version)}\]", changelog, re.M):
        errors.append(f"CHANGELOG.md missing heading ## [{version}]")

    cff_txt = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    if f'version: "{version}"' not in cff_txt and f"version: {version}" not in cff_txt:
        errors.append(f"CITATION.cff missing version {version}")
    if "swh:1:snp:" not in cff_txt:
        errors.append("CITATION.cff missing Software Heritage SWHID identifier (Playbook Item 30)")

    fy_txt = (ROOT / "lean" / "formalization.yaml").read_text(encoding="utf-8")
    if f'release_version: "{version}"' not in fy_txt:
        errors.append(f"lean/formalization.yaml missing release_version: \"{version}\"")

    tex_txt = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    if f"Preprint v{version}" not in tex_txt:
        errors.append(f"paper/main.tex missing Preprint v{version}")

    web_txt = (ROOT / "src" / "web" / "index.html").read_text(encoding="utf-8")
    if f"v{version}" not in web_txt:
        errors.append(f"src/web/index.html missing v{version}")

    # 2. Build Standard v1.2.0 agent entry points (A32) & R4 banned files check
    if "@AGENTS.md" not in (ROOT / "CLAUDE.md").read_text(encoding="utf-8"):
        errors.append("CLAUDE.md missing @AGENTS.md")
    if "@./AGENTS.md" not in (ROOT / "GEMINI.md").read_text(encoding="utf-8"):
        errors.append("GEMINI.md missing @./AGENTS.md")
    if "alwaysApply: true" not in (ROOT / ".cursor" / "rules" / "build-standard.mdc").read_text(encoding="utf-8"):
        errors.append(".cursor/rules/build-standard.mdc missing alwaysApply: true")
    for banned in (
        ".github/PULL_REQUEST_TEMPLATE.md",
        ".github/pull_request_template.md",
        ".github/dependabot.yml",
        "renovate.json",
        ".github/copilot-instructions.md",
        ".github/FUNDING.yml",
    ):
        if (ROOT / banned).exists():
            errors.append(f"R4 banned file present: {banned}")

    # 3. repo.yaml Draft 2020-12 JSON Schema validation
    schema = json.loads((ROOT / "repo-standard.schema.json").read_text(encoding="utf-8"))
    allowed_top = set(schema["properties"].keys())
    required_top = set(schema["required"])
    try:
        import jsonschema  # type: ignore
        import yaml  # type: ignore

        manifest = yaml.safe_load((ROOT / "repo.yaml").read_text(encoding="utf-8"))
        jsonschema.validate(instance=manifest, schema=schema)
        schema_mode = "Draft-2020-12 jsonschema"
    except ImportError:
        top_keys = set(re.findall(r"^([a-z_]+):", (ROOT / "repo.yaml").read_text(encoding="utf-8"), re.M))
        missing = required_top - top_keys
        extra = top_keys - allowed_top
        if missing:
            errors.append(f"repo.yaml missing required schema keys: {sorted(missing)}")
        if extra:
            errors.append(f"repo.yaml has unexpected schema keys: {sorted(extra)}")
        schema_mode = "stdlib-strict-keys"
    except Exception as exc:
        errors.append(f"repo.yaml failed Draft 2020-12 schema validation: {exc}")
        schema_mode = "failed"

    # 4. Zero broken relative markdown links across ALL tracked .md files
    link_re = re.compile(r"!?\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
    for rel in tracked:
        if not rel.endswith(".md"):
            continue
        p = ROOT / rel
        txt = p.read_text(encoding="utf-8", errors="ignore")
        cleaned = re.sub(r"```[\s\S]*?```", "", txt)
        cleaned = re.sub(r"`[^`\n]+`", "", cleaned)
        for m in link_re.finditer(cleaned):
            href = m.group(1)
            if href.startswith(("http://", "https://", "mailto:", "#", "file://")):
                continue
            target = href.split("#", 1)[0]
            if not target:
                continue
            if not (p.parent / target).resolve().exists():
                errors.append(f"Broken relative link in {rel}: {href}")

    # 5. Palomar Lean 4.35 rules
    if not (ROOT / "lean" / "lake-manifest.json").exists():
        errors.append("Missing lean/lake-manifest.json (Palomar rule)")
    for rel in tracked:
        if not rel.endswith(".lean"):
            continue
        p = ROOT / rel
        if p.is_symlink():
            errors.append(f"Palomar forbids symlinked .lean file: {rel}")
        lines = p.read_text(encoding="utf-8").splitlines()
        if not lines or lines[0].strip() != "module":
            errors.append(f"Palomar requires `module` header on line 1 of {rel}")
        if len(lines) > 10000:
            errors.append(f"Palomar 10,000-line limit exceeded in {rel} ({len(lines)} lines)")
    for ch_rel in ("lean/Challenge.lean", "lean/PalomarChallenge.lean"):
        ch = ROOT / ch_rel
        ch_lines = len(ch.read_text(encoding="utf-8").splitlines())
        if ch_lines > 1000 or ch.stat().st_size > 102400:
            errors.append(f"Palomar Challenge limit exceeded in {ch_rel} ({ch_lines} lines, {ch.stat().st_size} B)")

    # 5b. Statistical preregistration & schema v3 binding check
    stats_path = ROOT / "results" / "stats_eval.json"
    prereg_path = ROOT / "docs" / "preregistration.md"
    if stats_path.exists() and prereg_path.exists():
        import hashlib
        stats_data = json.loads(stats_path.read_text(encoding="utf-8"))
        if stats_data.get("bootstrap_resamples", 0) < 5000:
            errors.append(
                f"results/stats_eval.json bootstrap_resamples={stats_data.get('bootstrap_resamples')} < 5000"
            )
        expected_prereg = hashlib.sha256(prereg_path.read_bytes()).hexdigest()
        actual_prereg = stats_data.get("preregistration_sha256")
        if actual_prereg != expected_prereg:
            errors.append(
                f"results/stats_eval.json preregistration_sha256 {actual_prereg!r} != docs/preregistration.md {expected_prereg!r}"
            )
        if "power_analysis" not in stats_data:
            errors.append("results/stats_eval.json missing power_analysis block")

    # 6. Zero forbidden unformed entity, zero template placeholders, SPDX headers, zero external CDN scripts
    forbidden_entity = "0thernes " + "LLC"
    ph_re = re.compile(r"\{\{[A-Z0-9_]+\}\}")
    cdn_re = re.compile(r"<(?:script|link)[^>]+(?:src|href)\s*=\s*['\"]https?://", re.I)
    for rel in tracked:
        p = ROOT / rel
        if p.suffix.lower() in {".pdf", ".gz", ".tsr", ".ots", ".png", ".jpg", ".olean", ".ilean"}:
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        if forbidden_entity in txt:
            errors.append(f"Forbidden unformed entity '{forbidden_entity}' found in {rel}")
        if p.name not in {"Audit-Repo.ps1", "audit-repo.sh", "check_repo_integrity.py"} and ph_re.search(txt):
            errors.append(f"Unexpanded template placeholder found in {rel}")
        if p.suffix in {".lean", ".rs", ".js", ".mjs", ".py", ".sh"} and p.name not in {"Audit-Repo.ps1", "audit-repo.sh"}:
            head = "\n".join(txt.splitlines()[:6])
            if "SPDX-License-Identifier" not in head:
                errors.append(f"Missing SPDX-License-Identifier header in {rel}")
        if rel.startswith("src/web/") and cdn_re.search(txt):
            errors.append(f"External CDN asset without local bundling in {rel}")

    if errors:
        print("INTEGRITY CHECK FAILED:", file=sys.stderr)
        for e in errors:
            print("  -", e, file=sys.stderr)
        return 1

    print(
        f"PASS: Structural integrity verified across {len(tracked)} files "
        f"(v{version}, repo.yaml={schema_mode}, 0 broken links, Palomar rules OK, 0 LLC/placeholders, 100% SPDX, 0 CDN)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
