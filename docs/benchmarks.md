# Hardware-Tagged Interactive Kernel Benchmarks (`docs/benchmarks.md`)

Reproduce read-only via `npm run bench` (pass `node scripts/bench.mjs --write` to update `results/benchmarks.json`).

## Host Environment
- **CPU:** Intel(R) Core(TM) Ultra 9 275HX (24 logical cores)
- **Platform / Runtime:** `win32-x64` · Node.js `v25.8.2`
- **Protocol:** Warmup followed by 15 timed batches with per-iteration input variation (preventing V8 dead-code/invariant hoisting), reporting median and p95 per-operation latency against hard budgets. Note that `oct_mul_1000x_exact_bigint` chains 1,000 consecutive exact `BigInt` octonion multiplications (growing operands to ~2,585 bits across 64,000 arbitrary-precision multiplications); its `35.00 ms` budget honestly accounts for growing-precision BigInt arithmetic across shared CI runners.

| Kernel | Hard Budget (ms) | Median (ms) | p95 (ms) | Status |
|---|---:|---:|---:|---|
| `oct_mul_1000x_exact_bigint` | 35.00 | 13.1975 | 16.3593 | PASS |
| `s6_nijenhuis_100x_exact_bigint` | 8.00 | 1.1456 | 1.4515 | PASS |
| `albert_27d_freudenthal_adjoint_20x` | 10.00 | 0.2834 | 0.5914 | PASS |
| `e8_240_petrie_3d_frame` | 4.00 | 0.1626 | 0.3365 | PASS |
| `fibonacci_256_braid_and_markov_20k` | 8.00 | 0.0998 | 0.2817 | PASS |

All 5 observatory kernels run comfortably inside their hard latency budgets (with all 4 real-time frame kernels `< 1.5 ms`, well under the `16.67 ms` 60 FPS budget).
