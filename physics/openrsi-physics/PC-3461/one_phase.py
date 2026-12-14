"""Check the flux bound and both phase regions in ONE_PHASE.md."""

from fractions import Fraction as F
from math import factorial
from pathlib import Path
import subprocess
import tempfile

from verify_order_phase import certify

if not __debug__:
    raise RuntimeError("Use assertions.")

ROOT = Path(__file__).resolve().parent
K = F(".03847")
R = F(".074")
rho = F(".9569")
S = F(26, 25)
gc = F(".42")
C, L = F("1.16"), F("2.2")
P = F(5, 2)
r = P - F("5.75") * 8 / 35
U = F(".066")
b1 = F(5, 26)
m = F(7, 26)


def endpoint(g):
    return 6 * g - 4 + R / g**3 + K * g**3 / R**2


def preliminaries():
    delta = F(1, 12500)
    k1 = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    assert b1**2 * F(".002") < delta
    assert k1 * (1 - delta) > K > F(32, 729) * rho**3
    assert (1 + delta / 2) ** 3 * (1 - delta) > 1
    a = 2 * m / (3 * (1 - m)) + 2 * m / (3 * (1 - 2 * m))
    assert F(".796") ** 2 < a < 1
    V = F(32, 3) / F("3.14") ** 2 - 1
    assert (1 - b1) / b1 * ((1 - a) * V / F("1.796") ** 2 + delta / (1 - a)) < F(".04")
    assert F(".208") ** 2 > 1 - rho
    assert F(4, 81) * F("1.208") ** 2 < R
    z = F(".3935")
    slope = 6 - 3 * R / z**4 + 3 * K * z * z / R**2
    assert slope > 0 and endpoint(z) - slope * z > 0
    v = F("4.96") * b1
    assert R < 2 * m**3 * (1 - m) * sum(v**i / factorial(i) for i in range(10))
    assert gc == (4 + S) / 12
    assert 2 * rho / (3 * F(".06")) - 4 > P * P
    assert K * F(".06") ** 3 / F(".0008") ** 2 - 4 > P * P
    assert F(".425") ** 3 < 2 * K < F(".426") ** 3
    assert 2 * rho / 3 > F(".637933333")
    assert rho > F(".978") ** 2
    assert 4 * 10 * R * F(".022") < U
    assert R**3 < 2 * K * gc**6
    assert z < gc and 6 * gc - 4 + 2 * R / gc**3 - K * gc**3 / R**2 < 0
    assert 6 - 6 * R / F(1, 2) ** 4 < 0
    assert 6 - 6 * R / F(3, 5) ** 4 - 3 * K * F(1, 2) ** 2 / R**2 < 0
    assert 6 - 3 * K * F(3, 5) ** 2 / R**2 < 0
    print("PASS order-one cutoff, flux bound and phase prerequisites", flush=True)


def high(a, b, c, d):
    D = endpoint(a)
    if D * c * c > 1:
        return True
    T = (12 * b - 4 - S + U * d * max(0, 12 * b - 4)) / (1 - S * d * d) - 10 * R * D * (
        1 + c * c * D / 4
    ) / d
    tau = T * (d * d if T >= 0 else c * c)
    if tau >= C:
        return False
    V = F(25, 4) - F(35, 4) * b
    J = F(35, 8) * (1 - r * (c if T >= 0 else d))
    return C * (V - T * J * J / (C - d * d * T)) - L * tau > 0


def compact():
    rows = [
        list(map(int, s.split()))
        for s in (ROOT / "one_phase_coefficients.txt").read_text().splitlines()
    ]
    assert len(rows) == 51 and all(len(h) == 4 and h[2] >= 0 for h in rows)
    assert all(abs(v) <= 20 * 10**6 for h in rows for v in h)
    assert rows[0][0] == rows[0][3] == 0
    assert rows[-1] == [5750000, 0, 0, 10000000]
    data = "".join(" ".join(map(str, h)) + "\n" for h in rows)
    with tempfile.TemporaryDirectory(prefix="pc3461-one-phase-") as d:
        exe = Path(d) / "compact"
        subprocess.run(
            ["c++", "-std=c++17", "-O3", "-ftrapv", ROOT / "one_phase.cpp", "-o", exe],
            check=True,
        )
        subprocess.run([exe], check=True, input=data, text=True)
    return F(sum(h[1] for h in rows), 10**7)


def bounds(central):
    assert 0 < r < P and C * C / L < F(".7822") ** 2
    j = S / P**2
    tail = 4 / P * (sum(j**i / (2 * i + 1) for i in range(10)) + j**10 / (21 * (1 - j)))
    tail += 2 * U / (P**2 - S)
    assert j < 1 and tail < F("1.725")
    assert central < F("2.996")
    length = 2 * F(22, 7) * F(".7822") + central + tail
    assert length < F("9.65") and F("3.14") ** 2 > F("9.65") ** 2 * b1 * F(".55")
    a = 1 + 2 / (b1 * F(".55"))
    assert a / (1 - 1 / (4 * a)) < F("4.5") ** 2
    print("PASS order one, length < 9.65, .55 < h < 1.04, |w| < 4.5, u < 4.96 b")


if __name__ == "__main__":
    preliminaries()
    nh = certify(high, gc, F(1), F(0), 1 / P)
    print("PASS exterior phase region, terminal boxes", nh, flush=True)
    bounds(compact())
