# OCTONIONICA Task Runner (Build Standard v1.2.0)
set shell := ["bash", "-eu", "-o", "pipefail", "-c"]

default:
    @just --list

verify:
    cd lean && lake build --wfail && lake env lean VerifyAxioms.lean > ../results/lean_axioms.txt
    python3 scripts/test_negative_kernel.py
    python3 test/lattice_shells.py
    cd native && cargo check --all-targets && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512
    REQUIRE_RUST_ORACLE=1 npm run verify:all
    npm run examples
    node scripts/stats_eval.mjs --check
    python3 scripts/verify_exact.py --check-checksums
    python3 scripts/check_readme_axioms.py
    python3 scripts/check_repo_integrity.py
    python3 scripts/stamp_timestamps.py --verify

reproduce:
    python3 scripts/verify_exact.py --check-checksums
    python3 scripts/check_readme_axioms.py
    python3 scripts/check_repo_integrity.py
    python3 scripts/stamp_timestamps.py --verify
    cd lean && lake clean && lake build --wfail && lake env lean VerifyAxioms.lean
    python3 scripts/test_negative_kernel.py
    python3 test/lattice_shells.py
    cd native && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512
    REQUIRE_RUST_ORACLE=1 npm run verify:all && npm run examples && node scripts/stats_eval.mjs --check && npm run bench && npm run build:pages
    python3 scripts/package_dist.py

rollback rev:
    git revert --no-edit {{rev}}
    python3 scripts/make_manifest.py

lean:
    cd lean && lake build --wfail && lake env lean VerifyAxioms.lean

comparator:
    cd lean && lake comparator --config comparator.json --paranoid && lake check --paranoid

negtest:
    python3 scripts/test_negative_kernel.py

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
    python3 scripts/check_repo_integrity.py
