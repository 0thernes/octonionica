# Operations, Backup, Mirror & Rollback Runbook (`docs/operations.md`)

## Local Server Operation
```bash
HOST=127.0.0.1 PORT=4173 LOG_FORMAT=json node server.mjs
curl -fsS http://127.0.0.1:4173/healthz
```

## Git Bundle Offline Backup & Archival Mirror
```bash
# Create self-contained offline git bundle
git bundle create ../octonionica-v1.0.0.bundle --all
git bundle verify ../octonionica-v1.0.0.bundle

# Trigger Software Heritage permanent archival snapshot
curl -X POST https://archive.softwareheritage.org/api/1/origin/save/git/url/https://github.com/0thernes/octonionica/
```

## Rollback Procedure (Linear Direct-to-`main` History)
Because the repository uses a strictly linear history without force-pushes:
```bash
git log --oneline -n 10
git revert <bad-commit-sha>
python3 scripts/make_manifest.py
python3 scripts/stamp_timestamps.py --mint
git add -A && git commit -m "revert: restore verified state" && git push origin main
```

## Release Tag Recovery
Never rewrite a published `v*` tag; publish a subsequent patch version (`v1.0.1`) with updated `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`, `.tsr`, `.ots`, and Software Heritage snapshot.
