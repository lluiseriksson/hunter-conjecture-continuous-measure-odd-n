#!/usr/bin/env python3
"""Generate publication-grade STIX figures for Cycle 34."""
from pathlib import Path
import numpy as np
from scipy.optimize import minimize_scalar
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 8.2,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.28,
})

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)


def H_ab(alpha, beta, t, m):
    ca = np.zeros(m + 1); cb = np.zeros(m + 1)
    ca[0] = cb[0] = 1.0
    for j in range(1, m + 1):
        ca[j] = ca[j - 1] * (alpha + j - 1) / j
        cb[j] = cb[j - 1] * (beta + j - 1) / j * (-t)
    return np.convolve(ca, cb)[:m + 1]


def M_ab(alpha, beta, k):
    m = 2 * k
    def f(th):
        u = np.cos(th) / np.sqrt(alpha)
        v = np.sin(th) / np.sqrt(beta)
        return H_ab(alpha, beta, v / u, m)[m] * (u ** m)
    res = minimize_scalar(f, bounds=(1e-6, np.pi / 2 - 1e-6), method="bounded", options={"xatol": 1e-13})
    u = np.cos(res.x) / np.sqrt(alpha)
    v = np.sin(res.x) / np.sqrt(beta)
    return res.fun, v / u


def m_cont(n, k):
    val = 1.0 / (n ** k)
    for j in range(k):
        val *= (n / 2.0 + j) / (j + 1)
    return val


# --- FIGURE 1 ---
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1))

alphas = np.linspace(0.5, 4.5, 161)
vals_k2 = [M_ab(a, 5.0 - a, 2)[0] for a in alphas]

ax1.plot(alphas, vals_k2, color="#1b4965", lw=2.2, label=r"$\mathcal{M}(\alpha, 5-\alpha)$ ($2k=4$)")
ax1.axhline(7 / 40, color="#1b4965", ls="--", lw=1.0, alpha=0.7)
ax1.scatter([2.5], [7 / 40], color="#c1121f", s=55, zorder=5, label=r"Continuous min $\alpha=\frac{5}{2}$ ($\frac{7}{40}=0.175$)")
m32, _ = M_ab(3.0, 2.0, 2)
m41, _ = M_ab(4.0, 1.0, 2)
ax1.scatter([2.0, 3.0], [m32, m32], color="#2a9d8f", marker="s", s=52, zorder=5, label=r"Odd global min $(3,2)$ ($0.17849$)")
ax1.scatter([1.0, 4.0], [m41, m41], color="#e76f51", marker="^", s=52, zorder=5, label=r"Unbalanced $(4,1)$ ($0.22153$)")
ax1.annotate(r"$\mathcal{M}'(\alpha) = \int_{-v}^u \Phi(t)\,dt > 0$",
             xy=(3.55, M_ab(3.55, 1.45, 2)[0]), xytext=(2.75, 0.242),
             arrowprops=dict(arrowstyle="->", color="#1b4965", lw=1.1), fontsize=8.8, color="#1b4965")
ax1.set_xlabel(r"Positive mass parameter $\alpha \in (0, 5)$")
ax1.set_ylabel(r"Two-value spherical minimum $\mathcal{M}(\alpha, 5-\alpha)$")
ax1.set_title(r"(a) Continuous-Measure Relaxation ($n=5, 2k=4$)")
ax1.set_ylim(0.165, 0.285)
ax1.legend(loc="upper center", frameon=True, framealpha=0.92)

odd_ns = np.array([3, 5, 7, 9, 11, 13, 15, 17, 19, 21])
colors = ["#1b4965", "#2a9d8f", "#d4a017", "#e76f51"]
markers = ["o", "s", "^", "D"]
for k, col, mk in zip([2, 3, 4, 6], colors, markers):
    ts = [M_ab((n + 1) // 2, (n - 1) // 2, k)[1] for n in odd_ns]
    ax2.plot(odd_ns, ts, color=col, marker=mk, ms=5, lw=1.8, label=rf"$2k = {2*k}$")
ax2.plot(odd_ns, (odd_ns + 1) / (odd_ns - 1), color="#555555", ls=":", lw=1.4, label=r"Upper ceiling $\frac{r+1}{r} = \frac{n+1}{n-1}$")
ax2.axhline(1.0, color="#888888", ls="--", lw=0.9)
ax2.annotate(r"$t_*(1,2)=2^{2/3}\approx 1.5874$", xy=(3, 2**(2/3)), xytext=(6.2, 1.72),
             arrowprops=dict(arrowstyle="->", color="#1b4965", lw=1.0), fontsize=8.8, color="#1b4965")
ax2.set_xlabel(r"Odd dimension $n = 2r + 1$")
ax2.set_ylabel(r"Optimal asymmetry ratio $t_* = v/u$")
ax2.set_title(r"(b) Exact Odd-$n$ Asymmetry Ratio $t_*(r, k)$")
ax2.set_xticks(odd_ns)
ax2.set_ylim(0.95, 2.08)
ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

fig.tight_layout()
fig.savefig(OUT / "fig1_continuous_relaxation_and_interlacing.pdf")
fig.savefig(OUT / "fig1_continuous_relaxation_and_interlacing.png")
plt.close(fig)

# --- FIGURE 2 ---
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1))

ns_bif = np.arange(3, 13)
delta_u_vals = []
for n in ns_bif:
    p = n - 1
    hm, t_star = M_ab(float(p), 1.0, 2)
    u = 1.0 / np.sqrt(p + t_star**2)
    h = H_ab(float(p), 1.0, t_star, 4) * np.array([u**j for j in range(5)])
    lam = 4.0 * h[4]
    qp_u = h[2] + 2.0 * h[1] * u + 3.0 * h[0] * u**2
    delta_u_vals.append(qp_u - lam)

ax1.axhline(0.0, color="#333333", ls="--", lw=1.1)
ax1.axvline(7.0, color="#c1121f", ls=":", lw=1.2)
ax1.plot(ns_bif, delta_u_vals, color="#1b4965", marker="o", ms=6, lw=2.0, label=r"$\delta_u = Q'(u) - \lambda$ on $(n-1, 1)$")
ax1.scatter([7], [0.0], color="#c1121f", s=75, zorder=6, label=r"Bifurcation $n=7$: $t_*=4,\; h_4=\frac{5}{22},\; \delta_u=0$")
ax1.fill_between([2.7, 7.0], -0.12, 0.55, color="#2a9d8f", alpha=0.08)
ax1.fill_between([7.0, 12.3], -0.12, 0.55, color="#e76f51", alpha=0.08)
ax1.text(4.8, 0.36, "Strict local min\n$(1,1,n-2)$ saddle exists", fontsize=8.3, color="#1f6f64", ha="center")
ax1.text(9.8, 0.22, "Strict saddle\n$(1,1,n-2)$ annihilated", fontsize=8.3, color="#a83b24", ha="center")
ax1.set_xlabel(r"Dimension $n$")
ax1.set_ylabel(r"Within-block Hessian eigenvalue $\delta_u$")
ax1.set_title(r"(a) Transcritical Bifurcation of $(n-1, 1)$ ($2k=4$)")
ax1.set_xlim(2.7, 12.3)
ax1.set_ylim(-0.11, 0.52)
ax1.set_xticks(ns_bif)
ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

odd_grid = np.array([3, 5, 7, 11, 15, 21, 31, 51, 81, 121])
for k, col, mk in zip([2, 3, 4, 5], colors, markers):
    asym = 20.0 * k * (k - 1) / 9.0
    scaled = []
    for n in odd_grid:
        r = (n - 1) // 2
        mv, _ = M_ab(float(r + 1), float(r), k)
        mc = m_cont(float(n), k)
        scaled.append((n ** 3) * (mv / mc - 1.0))
    ax2.plot(odd_grid, scaled, color=col, marker=mk, ms=4.5, lw=1.8,
             label=rf"$k={k}$ (limit $\frac{{{20*k*(k-1)}}}{{9}}={asym:.2f}$)")
    ax2.axhline(asym, color=col, ls="--", lw=1.0, alpha=0.75)

ax2.set_xscale("log")
ax2.set_xlabel(r"Odd dimension $n = 2r + 1$ (log scale)")
ax2.set_ylabel(r"$n^3 \left(\mathcal{M}(r+1, r)/m_{\mathrm{cont}}(n, 2k) - 1\right)$")
ax2.set_title(r"(b) Universal $O(n^{-3})$ Parity-Defect Law $\frac{20k(k-1)}{9n^3}$")
ax2.set_ylim(0, 49)
ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

fig.tight_layout()
fig.savefig(OUT / "fig2_bifurcation_and_parity_defect.pdf")
fig.savefig(OUT / "fig2_bifurcation_and_parity_defect.png")
plt.close(fig)
print("FIGURES_GENERATED_OK")
