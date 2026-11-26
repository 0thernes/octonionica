# Hardware-Tagged Interactive Kernel Benchmarks (`docs/benchmarks.md`)

Reproduce via `npm run bench` (outputs `results/benchmarks.json`).

## Host Environment
- **CPU:** Intel(R) Core(TM) Ultra 9 275HX (24 logical cores)
- **Platform / Runtime:** `win32-x64` · Node.js `v25.8.2`
- **Protocol:** Warmup followed by 15 timed batches reporting median and p95 per-operation latency against hard interactive frame budgets.

| Kernel | Hard Budget (ms) | Median (ms) | p95 (ms) | Status |
|---|---:|---:|---:|---|
| `oct_mul_1000x_exact_bigint` | 10.00 | 6.3850 | 7.0401 | PASS |
| `s6_nijenhuis_100x_exact_bigint` | 8.00 | 0.9605 | 1.2758 | PASS |
| `albert_27d_freudenthal_adjoint_20x` | 10.00 | 0.2045 | 0.3230 | PASS |
| `e8_240_petrie_3d_frame` | 4.00 | 0.0792 | 0.1092 | PASS |
| `fibonacci_256_braid_and_markov_20k` | 8.00 | 0.0649 | 0.1047 | PASS |

All 5 interactive observatory kernels run comfortably inside hard 60 FPS frame budgets (`< 16.67 ms`).
