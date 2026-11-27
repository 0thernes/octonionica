# Pre-Registered Statistical Analysis Plan (`docs/preregistration.md`)

**Pre-Registered Design (`scripts/stats_eval.mjs` -> `results/stats_eval.json`, schema `octonionica-stats-v2`):**
- **Sample Size:** $n = 20$ paired deterministic seeds (`2026017 + 7919 * i` for `i = 0..19`).
- **Haar-Uniform Sphere Sampling:** All unit-sphere samples on $S^{15}$, $S^7$, and $S^6$ are generated via exact **Box–Muller isotropic Gaussian projection** (`Z ~ N(0, I_d)`, normalized by `||Z||_2`), ensuring true rotation-invariant Haar measure without cube-corner bias.
- **Primary Inference Test:** Exact paired sign-flip permutation test enumerating all $2^{20} = 1{,}048{,}576$ sign assignments (one-sided minimum attainable $p_{\mathrm{raw}} = 2^{-20} = 9.53674 \times 10^{-7}$ for directional hypotheses `H1`–`H4`; exact two-sided test for true-null negative control `H0_null`).
- **Multiple-Testing Control:** Holm–Bonferroni family-wise error rate (FWER) control at $\alpha = 0.01$ across all $m = 4$ directional hypotheses (`H1`–`H4`).
- **Effect Sizes & Intervals:** Non-parametric Cliff's $\delta$, bias-corrected Hedges' $g$, and 5,000-resample deterministic bootstrap 95% confidence intervals on mean paired differences.

## Pre-Registered Hypotheses and Confirmed Results
| ID | Kind | Contrast (Treatment vs. Control) | Treat Mean $\pm$ SD | Ctrl Mean $\pm$ SD | 95% CI (Diff) | Cliff's $\delta$ | Hedges' $g$ | $p$-value | Outcome |
|---|---|---|---:|---:|---|---:|---:|---:|---|
| `H1` | Monte Carlo magnitude | Haar $S^{15}$ sedenion norm defect > Haar $S^7$ octonion preservation | $0.1410 \pm 0.0077$ | $0.0000 \pm 0.0000$ | $[0.1378, 0.1445]$ | $1.0000$ | $25.4803$ | $3.815 \times 10^{-6}$ (Holm) | CONFIRMED |
| `H2` | Monte Carlo magnitude | Haar $S^6$ Nijenhuis torsion ($\mathbb{E}=\frac{32}{3}=10.6667$) > $J_p$-collinear control | $10.7228 \pm 0.2613$ | $0.0000 \pm 0.0000$ | $[10.6125, 10.8361]$ | $1.0000$ | $56.8877$ | $3.815 \times 10^{-6}$ (Holm) | CONFIRMED (`CI brackets 32/3`) |
| `H3` | Stochastic vs. finite group | Fibonacci anyon 400-step Bloch voxel coverage > finite Ising/Clifford control | $151.10 \pm 8.50$ | $6.00 \pm 0.00$ | $[141.40, 148.60]$ | $1.0000$ | $23.6528$ | $3.815 \times 10^{-6}$ (Holm) | CONFIRMED |
| `H4` | Two-arm stochastic | Fibonacci $S^2$ covering radius (64-pt grid): 100-step > 400-step (reduction > 0) | $0.5624 \pm 0.1123$ | $0.2665 \pm 0.0212$ | $[0.2510, 0.3436]$ | $1.0000$ | $3.5903$ | $3.815 \times 10^{-6}$ (Holm) | CONFIRMED |
| `H0_null` | **True-Null Calibration Control** | Independent Haar $S^{15}$ sedenion batch A vs. batch B ($\mathbb{E}[\Delta]=0$, two-sided) | $0.1410 \pm 0.0077$ | $0.1440 \pm 0.0080$ | $[-0.0068, +0.0012]$ | $-0.2450$ | $-0.3671$ | $0.183002$ (exact 2-sided) | **NOT REJECTED (Calibrated)** |

## Epistemic Notes on Hypothesis Roles
- For `H1` and `H2`, strict positivity is already proved universally in Lean 4.35.0 (`sedenion_zero_divisor_collapse` / Theorem 2.3 and `s6_nijenhuis_universal_norm_obstruction` / Theorem 3.2). The Monte Carlo study estimates the exact Haar-uniform magnitudes on $S^{15}$ and $S^6$, with `H2`'s 95% CI $[10.6125, 10.8361]$ bracketing the exact analytical Haar expectation $\frac{32}{3} = 10.666667$.
- `H4` compares two genuinely stochastic arms with nonzero variance (100-step vs. 400-step random Fibonacci braid words covering a 64-point Fibonacci-spiral grid on $S^2$).
- `H0_null` verifies that our exact $2^{20}$ permutation harness does not generate false positives under a true null ($p = 0.1830 \ge 0.05$, 95% CI includes $0$).
