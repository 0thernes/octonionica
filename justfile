# OCTONIONICA Task Runner (Build Standard v1.2.0)
set shell := ["bash", "-eu", "-o", "pipefail", "-c"]

default:
    @just --list

verify:
    cd lean && lake build && lake env lean VerifyAxioms.lean > ../results/lean_axioms.txt
    cd native && cargo check --all-targets && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512
    npm run verify:all
    npm run examples
    python3 scripts/verify_exact.py --check-checksums
    python3 scripts/stamp_timestamps.py --verify

reproduce:
    cd lean && lake clean && lake build && lake env lean VerifyAxioms.lean
    cd native && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512
    npm run verify:all && npm run examples && npm run stats && npm run bench && npm run build:pages
    python3 scripts/verify_exact.py --check-checksums
    python3 scripts/stamp_timestamps.py --verify
    python3 scripts/package_dist.py

rollback rev:
    git revert --no-edit {{rev}}
    python3 scripts/make_manifest.py

lean:
    cd lean && lake build && lake env lean VerifyAxioms.lean

comparator:
    cd lean && lake comparator --config comparator.json --paranoid

rust:
    cd native && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512

test:
    npm run verify:all

bench:
    npm run bench

stats:
    npm run stats

paper:
    python3 scripts/generate_figures.py
    python3 scripts/package_dist.py

site:
    npm run build:pages

manifest:
    python3 scripts/make_manifest.py

timestamps:
    python3 scripts/stamp_timestamps.py --verify

serve:
    node server.mjs

audit:
    bash scripts/audit-repo.sh
