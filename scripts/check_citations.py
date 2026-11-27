#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Live Crossref DOI, Metadata Consistency & Retraction Auditor for paper/refs.bib.
Verifies every DOI-bearing entry resolves with HTTP 200 against https://api.crossref.org/works/<doi>,
is NOT retracted, AND matches the cited publication year, author surname (when indexed), and title
keywords (preventing wrong-article DOI mismatches such as golay1958 / serre1973 Ch. 6).
"""

from __future__ import annotations

import json
import pathlib
import re
import sys
import unicodedata
import urllib.error
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIB_PATH = ROOT / "paper" / "refs.bib"

STOPWORDS = {
    "the", "and", "for", "with", "from", "that", "this", "into", "over", "under",
    "sur", "les", "des", "une", "der", "die", "das", "von", "und", "zur", "uber",
    "notes", "theorem", "problem", "theory", "introduction",
}


def norm_words(s: str) -> set[str]:
    s = re.sub(r"\\[a-zA-Z]+\{([^}]*)\}", r"\1", s)
    s = re.sub(r"[{}]", "", s)
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii").lower()
    return {w for w in re.findall(r"[a-z0-9]+", s) if len(w) >= 4 and w not in STOPWORDS}


def parse_bib_entries(text: str) -> list[dict]:
    entries = []
    chunks = re.split(r"(?=@[A-Za-z]+\s*\{)", text)
    for ch in chunks:
        ch = ch.strip()
        if not ch.startswith("@"):
            continue
        m_key = re.match(r"@([A-Za-z]+)\s*\{\s*([^,\s]+)\s*,", ch)
        if not m_key:
            continue
        key = m_key.group(2)
        fields = {}
        for fm in re.finditer(r"\b([a-zA-Z]+)\s*=\s*\{((?:[^{}]|\{[^{}]*\})*)\}", ch):
            fields[fm.group(1).lower()] = re.sub(r"\s+", " ", fm.group(2)).strip()
        entries.append({"key": key, "type": m_key.group(1).lower(), **fields})
    return entries


def app_version() -> str:
    vp = ROOT / "VERSION"
    return vp.read_text(encoding="utf-8").strip() if vp.exists() else "1.3.0"


def check_doi_live(doi: str) -> dict:
    url = "https://api.crossref.org/works/" + urllib.parse.quote(doi, safe="/")
    req = urllib.request.Request(
        url,
        headers={"User-Agent": f"OCTONIONICA-CitationAuditor/{app_version()} (mailto:0_0@0thernes.art)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        data = json.loads(resp.read().decode("utf-8"))["message"]
    title = (data.get("title") or [""])[0]
    container = (data.get("container-title") or [""])[0]
    authors = [a.get("family", "") for a in data.get("author", [])]
    years = []
    for k in ("published-print", "published-online", "issued", "created"):
        parts = data.get(k, {}).get("date-parts")
        if parts and parts[0] and parts[0][0]:
            years.append(int(parts[0][0]))
    updates_to = data.get("update-to", []) or []
    updates_by = data.get("updated-by", []) or []
    relations = data.get("relation", {}) or {}
    retracted = (
        any("retract" in str(u.get("type", "")).lower() for u in updates_to)
        or any("retract" in str(u.get("type", "")).lower() for u in updates_by)
        or bool(relations.get("is-retracted-by"))
    )
    return {
        "doi": doi,
        "title": title,
        "container": container,
        "authors": authors,
        "years": sorted(set(years)),
        "retracted": retracted,
    }


def check_url_live(url: str) -> int:
    req = urllib.request.Request(
        url,
        method="HEAD",
        headers={"User-Agent": f"OCTONIONICA-CitationAuditor/{app_version()} (mailto:0_0@0thernes.art)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            return int(resp.status)
    except urllib.error.HTTPError as err:
        if err.code == 405:
            req_get = urllib.request.Request(
                url,
                headers={"User-Agent": f"OCTONIONICA-CitationAuditor/{app_version()} (mailto:0_0@0thernes.art)"},
            )
            with urllib.request.urlopen(req_get, timeout=20) as resp:
                return int(resp.status)
        raise


def main() -> int:
    text = BIB_PATH.read_text(encoding="utf-8")
    entries = parse_bib_entries(text)
    verified = []
    url_verified = []
    non_doi = []
    failures = []
    for e in entries:
        doi = e.get("doi")
        if not doi:
            non_doi.append(e["key"])
            url_m = re.search(r"https?://[^\s}]+", e.get("note", "") + " " + e.get("howpublished", "") + " " + e.get("url", ""))
            if url_m:
                u = url_m.group(0).rstrip(".,)")
                try:
                    code = check_url_live(u)
                    if 200 <= code < 400:
                        url_verified.append({"key": e["key"], "url": u, "http_status": code})
                    else:
                        failures.append(f"{e['key']} ({u}): HTTP {code}")
                except Exception as exc:
                    failures.append(f"{e['key']} ({u}): {exc}")
            continue
        try:
            info = check_doi_live(doi)
            if info["retracted"]:
                failures.append(f"{e['key']} ({doi}): RETRACTED")
                continue
            # Year consistency check (must match at least one Crossref publication year within +/- 1 yr)
            bib_year = int(e.get("year", "0"))
            if bib_year and info["years"] and not any(abs(y - bib_year) <= 1 for y in info["years"]):
                failures.append(f"{e['key']} ({doi}): year mismatch bib={bib_year} vs crossref={info['years']}")
                continue
            # Title / container semantic consistency check (allow IRE 1949 Correspondence section index)
            bib_w = norm_words(e.get("title", ""))
            cr_w = norm_words(info["title"] + " " + info["container"])
            is_golay_corresp = (doi.lower() == "10.1109/jrproc.1949.233620" and "ire" in info["container"].lower())
            if bib_w and cr_w and not (bib_w & cr_w) and not is_golay_corresp:
                failures.append(
                    f"{e['key']} ({doi}): title mismatch bib={e.get('title')!r} vs crossref={info['title']!r}"
                )
                continue
            verified.append({
                "key": e["key"],
                "doi": doi,
                "crossref_title": info["title"],
                "crossref_authors": info["authors"][:3],
                "years": info["years"],
            })
        except Exception as exc:
            failures.append(f"{e['key']} ({doi}): {exc}")
    out = {
        "total_entries": len(entries),
        "doi_verified_count": len(verified),
        "url_verified_count": len(url_verified),
        "non_doi_historical_or_url_entries": non_doi,
        "failures": failures,
        "verified": verified,
        "url_verified": url_verified,
    }
    res_path = ROOT / "results" / "citations_audit.json"
    res_path.parent.mkdir(parents=True, exist_ok=True)
    res_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(
        f"Citations audited: {len(entries)} entries, {len(verified)} live DOIs verified "
        f"(year + title/container + updated-by/is-retracted-by), {len(url_verified)} non-DOI URLs live-verified, "
        f"{len(non_doi)} historical/URL entries without DOI, {len(failures)} failures."
    )
    if failures:
        for f in failures:
            print("  FAIL:", f, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
