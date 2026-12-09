import json
import subprocess
import sys
from decimal import Decimal, getcontext
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent


def test_zero_float_verifier_passes_and_matches_sha():
    res = subprocess.run(
        [sys.executable, str(ROOT / "verify" / "verify_zero_float.py")],
        capture_output=True, text=True, check=True,
    )
    data = json.loads(res.stdout)
    assert data["suites_passed"] == 5
    assert data["suites_total"] == 5
    assert data["MASTER_SHA256"] == "18f15f2fb7415455873015b1d20ec7fe2fa7731a5a637049f9684328fd353786"


def test_n3_degree4_exact_algebraic_value():
    x = 2.0 ** (1.0 / 3.0)
    m_exact = (5.0 - 2.0 * x - x * x) / 4.0
    t = 2.0 ** (2.0 / 3.0)
    h4 = (t**4 - 2*t**3 + 3*t**2 - 4*t + 5) / ((2 + t**2) ** 2)
    assert abs(h4 - m_exact) < 1e-14
    assert 3/16 < 5/24 < m_exact < 1/4


def test_n7_transcritical_bifurcation():
    u = 1.0 / np.sqrt(22.0)
    v = 4.0 * u
    a = np.array([u]*6 + [-v])
    assert abs(np.dot(a, a) - 1.0) < 1e-15
    h = np.zeros(5); h[0] = 1.0
    for xi in a:
        for j in range(1, 5):
            h[j] += xi * h[j - 1]
    assert abs(h[4] - 5.0 / 22.0) < 1e-15
    lam = 4.0 * h[4]
    qp_u = h[2] + 2 * h[1] * u + 3 * h[0] * u**2
    assert abs(qp_u - lam) < 1e-15


def test_envelope_integral_monotonicity():
    from scipy.optimize import minimize_scalar
    def H_ab(a, b, t, m):
        ca = np.zeros(m + 1); cb = np.zeros(m + 1); ca[0] = cb[0] = 1.0
        for j in range(1, m + 1):
            ca[j] = ca[j - 1] * (a + j - 1) / j
            cb[j] = cb[j - 1] * (b + j - 1) / j * (-t)
        return np.convolve(ca, cb)[:m + 1]
    for n, k in [(3, 2), (5, 3), (7, 4)]:
        prev = -1.0
        for a in np.linspace(n / 2.0, n - 0.5, 8):
            b = n - a
            res = minimize_scalar(
                lambda th: H_ab(a, b, (np.sin(th)/np.sqrt(b))/(np.cos(th)/np.sqrt(a)), 2*k)[2*k] * (np.cos(th)/np.sqrt(a))**(2*k),
                bounds=(1e-6, np.pi/2 - 1e-6), method="bounded", options={"xatol": 1e-13}
            )
            assert res.fun > prev - 1e-14
            prev = res.fun


def test_universal_parity_defect_asymptotic():
    # High-precision Decimal avoids float64 cancellation in alternating sums at large n
    getcontext().prec = 50
    def h_val_dec(a: int, b: int, t: Decimal, deg: int) -> Decimal:
        ca = [Decimal(1)]
        cb = [Decimal(1)]
        for j in range(1, deg + 1):
            ca.append(ca[-1] * Decimal(a + j - 1) / Decimal(j))
            cb.append(cb[-1] * Decimal(b + j - 1) / Decimal(j) * (-t))
        num = sum(ca[j] * cb[deg - j] for j in range(deg + 1))
        den = (Decimal(a) + Decimal(b) * t * t) ** (deg // 2)
        return num / den

    n = 501
    r = 250
    for k in [2, 3, 4]:
        # Golden-section search on [1, (r+1)/r] in 50-digit Decimal
        lo = Decimal(1)
        hi = Decimal(r + 1) / Decimal(r)
        phi = (Decimal(5).sqrt() - Decimal(1)) / Decimal(2)
        c = hi - phi * (hi - lo)
        d = lo + phi * (hi - lo)
        fc = h_val_dec(r + 1, r, c, 2 * k)
        fd = h_val_dec(r + 1, r, d, 2 * k)
        for _ in range(120):
            if fc < fd:
                hi, d, fd = d, c, fc
                c = hi - phi * (hi - lo)
                fc = h_val_dec(r + 1, r, c, 2 * k)
            else:
                lo, c, fc = c, d, fd
                d = lo + phi * (hi - lo)
                fd = h_val_dec(r + 1, r, d, 2 * k)
        fmin = fc if fc < fd else fd
        mc = Decimal(1) / (Decimal(n) ** k)
        for j in range(k):
            mc *= (Decimal(n) / Decimal(2) + Decimal(j)) / Decimal(j + 1)
        scaled = float((Decimal(n) ** 3) * (fmin / mc - Decimal(1)))
        target = 20.0 * k * (k - 1) / 9.0
        assert abs(scaled - target) / target < 0.03


def test_figures_exist():
    for name in [
        "fig1_continuous_relaxation_and_interlacing.pdf",
        "fig1_continuous_relaxation_and_interlacing.png",
        "fig2_bifurcation_and_parity_defect.pdf",
        "fig2_bifurcation_and_parity_defect.png",
    ]:
        p = ROOT / "figures" / name
        assert p.exists() and p.stat().st_size > 10_000
