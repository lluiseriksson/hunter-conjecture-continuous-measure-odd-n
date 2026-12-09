# Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima ($n=3$ and Degree $4$), and the Universal $\frac{20k(k-1)}{9n^3}$ Parity-Defect Law

[![CI](https://github.com/lluiseriksson/hunter-conjecture-continuous-measure-odd-n/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/hunter-conjecture-continuous-measure-odd-n/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete code, standalone `Init`-only Lean 4.36.0 formalization, AST-audited zero-float exact-$\mathbb{Q}$ verifier, STIX figures, and compiled LaTeX manuscript for the continuous-measure and odd-dimension resolution of **Hunter's spherical minimization problem (1977)** for even-degree complete homogeneous symmetric polynomials $h_{2k}(a_1,\dots,a_n)$ on $S^{n-1}$.

## Main Results

1. **Universal Continuous-Measure Hunter Theorem (all real $n>0$, all $k\ge 2$):** Over positive Borel measures $\mu$ with $\int d\mu=n$ and $\int t^2 d\mu=1$, $\mathcal{H}_{2k}(\mu)\ge m_{\mathrm{cont}}(n,2k)=\frac{1}{n^k}\binom{n/2+k-1}{k}$ uniquely at $\frac{n}{2}\delta_{1/\sqrt{n}}+\frac{n}{2}\delta_{-1/\sqrt{n}}$. Yields an independent one-page proof of Hunter's conjecture for all even $n=2r$ and a strict universal lower bound for all odd $n=2r+1$.
2. **Universal Balance Monotonicity of Two-Value Minima (all real $\alpha>\beta>0$, all $k\ge 2$):** $\mathcal{M}(\alpha,n-\alpha)$ is strictly increasing on $[n/2,n)$, proved via an exact Envelope Integral Law $D_+\mathcal{M}(\alpha)=\min_{t_*}\int_{-v}^u\Phi(t)\,dt>0$, generating-function asymmetry ($v>u$), exact Beta–Gamma Stein master identity, and a Beta single-sign-change theorem across all three parameter regimes.
3. **Exact Rank-1-Plus-Block-Diagonal Spherical Hessian Law & $(r,1,r)$ Saddle Theorem (all $n\ge 2$, all $k\ge 2$):** Every critical point on $S^{n-1}$ has $\le 3$ distinct values, $L=\lambda\mathbf{1}\mathbf{1}^\top+\bigoplus_\alpha \delta_\alpha(I_{n_\alpha}+\mathbf{1}_{n_\alpha}\mathbf{1}_{n_\alpha}^\top)$, $n_2\le 1$ at local minima, and every symmetric $(r,1,r)$ critical point is uniquely $(-u^r,0,u^r)$ with $\mathrm{det\_fac}(r,1,r)=\frac{1}{2}+\frac{r}{2k-2}>\frac{1}{2}$.
4. **Complete Unconditional Odd-$n$ Resolution for $n=3$ (all $k\ge 2$) and Degree $2k=4$ (all odd $n=2r+1\ge 3$):** Exact global minimizer $(u^{r+1},(-v)^r)$ governed at $2k=4$ by the universal cubic $r(r+1)s^3+3(r+1)s^2+6rs=6$ ($s=v/u-1\in(0,1/r)$), exact $m(3,4)=\frac{5-2\cdot 2^{1/3}-2^{2/3}}{4}$, and exact transcritical bifurcation of the unbalanced $(n-1,1)$ branch at $n=7$ ($t_*=4, h_4=5/22, \delta_u=0$) proved algebraically via $C_p(p-2)=-\frac{(p+1)(p-1)(p-6)}{3}$.
5. **Universal Interlacing & Exact $\frac{20k(k-1)}{9n^3}$ Parity-Defect Law:** $m(2r+2,2k)<m_{\mathrm{cont}}(2r+1,2k)<m(2r+1,2k)<m(2r,2k)$ and $\mathcal{M}(r+1,r)/m_{\mathrm{cont}}(2r+1,2k) = 1 + \frac{20k(k-1)}{9n^3} + O(n^{-4})$.

## Independent Verification Layers

| Layer | File | Result |
|---|---|---|
| **Lean 4.36.0 (`Init`-only)** | `lean/HunterOddResolution.lean` + `lean/AuditAxiomsHunter.lean` | **20/20 theorems** (`-DwarningAsError=true`), 13 zero-axiom, 6 `[propext]`, 1 `[propext, Quot.sound]`, **0 `Classical.choice`**, **0 `sorryAx`** |
| **Pure-stdlib Zero-Float $\mathbb{Q}$** | `verify/verify_zero_float.py` | **5/5 suites PASS** (`0` floats, `0` `ast.Div`), `MASTER_SHA256 = 18f15f2fb7415455873015b1d20ec7fe2fa7731a5a637049f9684328fd353786` |
| **Pytest & Figures** | `tests/test_c34.py`, `scripts/generate_figures.py` | **6/6 PASS**, deterministic 300-DPI STIX PDF/PNG figures |

## Quick Reproduction

```bash
python3 verify/verify_zero_float.py
pytest -v tests/test_c34.py
lean -DwarningAsError=true lean/HunterOddResolution.lean
lean -DwarningAsError=true lean/AuditAxiomsHunter.lean
```

## License

- Code, Lean formalization, and scripts: **MIT License** (`LICENSE`).
- Exact rational certificate data (`data/exact_q_certificates.json`): **CC0-1.0**.
- Paper text & figures (`paper/`): **CC-BY-4.0**.
