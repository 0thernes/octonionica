# Pre-Registered Statistical Analysis Plan (`docs/preregistration.md`)

**Pre-Registered Design (`scripts/stats_eval.mjs` -> `results/stats_eval.json`):**
- **Sample Size:** $n = 20$ paired deterministic seeds (`2026017 + 7919 * i` for `i = 0..19`).
- **Primary Inference Test:** Exact one-sided paired sign-flip permutation test enumerating all $2^{20} = 1{,}048{,}576$ sign assignments (minimum attainable $p_{\mathrm{raw}} = 2^{-20} = 9.53674 \times 10^{-7}$).
- **Multiple-Testing Control:** Holm–Bonferroni family-wise error rate (FWER) control at $\alpha = 0.01$ across all $m = 4$ directional hypotheses.
- **Effect Sizes & Intervals:** Non-parametric Cliff's $\delta$, bias-corrected Hedges' $g$, and 4,000-resample deterministic bootstrap 95% confidence intervals on mean paired differences.

## Pre-Registered Hypotheses and Confirmed Results
| ID | Directional Hypothesis | Treat Mean $\pm$ SD | Ctrl Mean | 95% CI (Diff) | Cliff's $\delta$ | Hedges' $g$ | $p_{\mathrm{Holm}}$ | Outcome |
|---|---|---:|---:|---|---:|---:|---:|---|
| `H1` | 16D Sedenion norm-collapse defect > 8D Octonion exact preservation | $0.1508 \pm 0.0083$ | $0.0000$ | $[0.1468, 0.1542]$ | $1.0000$ | $25.2927$ | $3.815 \times 10^{-6}$ | CONFIRMED |
| `H2` | $S^6$ Nijenhuis torsion on random tangent pairs > $J_p$-collinear zero control | $10.7587 \pm 0.5820$ | $0.0000$ | $[10.5155, 11.0106]$ | $1.0000$ | $25.6247$ | $3.815 \times 10^{-6}$ | CONFIRMED |
| `H3` | Fibonacci anyon 400-step Bloch voxel coverage > finite Ising/Clifford control | $151.10 \pm 8.50$ | $6.00$ | $[141.40, 148.60]$ | $1.0000$ | $23.6528$ | $3.815 \times 10^{-6}$ | CONFIRMED |
| `H4` | Ramanujan $\tau(p)$ Deligne safety margin $1 - |\tau(p)|/(2 p^{11/2}) > 0$ across first 20 primes | $0.6241 \pm 0.2075$ | $0.0000$ | $[0.5336, 0.7121]$ | $1.0000$ | $4.1689$ | $3.815 \times 10^{-6}$ | CONFIRMED |
