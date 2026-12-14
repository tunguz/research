"""Order-zero angular and slope counts down to 159/160. See ZERO_SCHUR.md."""

from fractions import Fraction as F
from math import factorial
from multiprocessing import get_context

from odd_extend_bounds import low, root
from odd_extend_jets import frac
from odd_maximum import ONE, ZERO, P, Q, X, mean
from zero_attachment import tensor
from zero_disk import B, line, m, q, seed
import zero_wide as wide

if not __debug__:
    raise RuntimeError("Enable assertions.")

EPS = F(1, 160)
R = F(".207")
ORDER = 80
# Same denominators and comparison matrices as zero_wide, §2.
STEPS = [
    (None, 49, None, 0, 12, 8),
    (None, 49, None, 20, 0, 20),
    (245, 49, 490, 56, 0, 12),
    (147, 49, 490, 122, 0, 16),
    (126, 39, 490, 0, 38, 8),
    (78, 39, 250, 190, 0, 16),
    (60, 33, 250, 430, 0, 16),
    (46, 25, 250, 0, 64, 16),
    (37, 24, 178, 515, 0, 16),
    (33, 21, 175, 0, 68, 12),
    (32, 21, 170, 556, 0, 16),
]


def bounds():
    t = 1 - EPS * F(".335")
    assert 0 < t**3 < 1 - EPS
    tau = (1 - t) / (t - F(19, 44))
    tmax = (1 + 3 * tau / 4) / (1 - EPS)
    assert tmax < F("1.01")
    rmax = (1 - 8 * frac(m) / (3 * (1 + tau))) / B
    j = Q(8 * 77, 7 * 1250) * (5 + 45 * X**2 + 15 * X**4 - X**6)
    j0 = mean(j)
    assert frac(j0) == F(1408, 875) and j0 - j(0) < 3 and j(1) - j0 < 3
    moments = [abs(frac(mean((j - j0) ** k))) for k in range(33)]
    S = U = None
    for i, row in enumerate(STEPS):
        h, g, psi, a, c, d = [F(v, 256) if v is not None else None for v in row]
        assert a >= 0 and c >= 0 and d > 3 * EPS
        if U is not None:
            rmax = min(rmax, 1 + F(9, 5) * (tau + root(U / 3)))
        assert rmax < wide.exp_low(g), i
        if h is not None:
            upper = 44 * S / 75
            loss = (
                upper + root((U - upper**2) / 3)
                if upper**2 < 3 * U / 4
                else root(4 * U / 3)
            )
            assert (1 - F(9, 5) * loss) * wide.exp_low(h) > 1, i
        if psi is not None:
            y = F("2.1")
            for _ in range(6):
                assert 0 < y <= F("2.1")
                y = F(30, 11) * upper + root(3 * S / (F(3, 8) - y / 32))
            assert y < psi, i
        r = 3 * EPS / d
        rhs = EPS * frac(j0) * tmax + d * (
            sum((EPS / d) ** k * moments[k] / k for k in range(2, 33))
            + r**33 / (33 * (1 - r))
        )
        if c:
            S = rhs / c
        if a:
            U = rhs / a
    print("Final norm bound", root(U) / B, flush=True)
    assert root(U) / B < F(".196")
    print("PASS all eleven comparison domains and variance capture", flush=True)


def operators():
    q0 = frac(q)
    v0 = q0 / low(3)
    v1 = 2 * v0
    p0 = root(F(35, 16))
    for z, fp, fv, weights in [
        (0, ".76", ".96", [7832, 10001, 5107, 1117, 72, 7]),
        (1, ".884", ".424", [10001, 8433, 1720, 187, 3]),
    ]:
        js = range(1, 21)
        ids = range(2, 17)
        C = {}
        for i in ids:
            r2 = F(720 * factorial(i - 3), factorial(i + 3)) if z and i >= 3 else 1
            for j in js:
                for k in range(3, 21) if j in (1, 3) else [3]:
                    row = tensor(i, j, k)
                    C[i, j, k] = root(frac(row[z]) ** 2 * row[-1] * r2)

        def tail(a0, a1, e):
            return (F(".006") if z else 1) * (
                F("1.021") * a0
                + F(".118") * a1
                + (F("1.021") if z else F(6, 294)) * B * e
            )

        w = {j: weights[j // 2] if j % 2 and j // 2 < len(weights) else 1 for j in js}
        cw = {i: sum(C[i, j, 3] * w[j] for j in js) for i in ids}
        gram = max(sum(C[i, j, 3] * cw[i] for i in ids) / w[j] for j in js)
        hp = tail(2 * q0 * p0 / low(210 * 208), v1, p0)
        assert gram + hp**2 < F(fp) ** 2
        hv = tail(v0, v1, root(7))
        lv = 0
        for j in (1, 3):
            rows = [sum(C[i, j, k] for k in range(4, 21)) for i in ids]
            cols = [sum(C[i, j, k] for i in ids) for k in range(4, 21)]
            lv += max(rows) * max(cols) + hv**2
        assert lv < F(fv) ** 2
    print(
        "PASS weighted Gram bounds for constant input and first harmonics", flush=True
    )


def chart():
    N, H, V, C = map(F, (".2179", ".156", ".374", ".068"))
    assert R**2 + C**2 < N**2
    assert F(".8") * C + F("1.24") * N * V < H
    assert F(".76") * N + (F(".96") * R + F("2.05") * C + F("1.4") * H) * V < V
    den = 1 - F(".6") * N * V
    assert den > 0
    assert (
        R * (F(".884") * N + (F(".424") * R + F("1.74") * C + F(".67") * H) * V)
        < den * C
    )
    assert frac(q) * (H + N / low(3)) < F(".19")
    slope = 3 * R * root(1 + V**2) / den
    assert H + root(8) * N + slope * (1 + 2 * B) < 2
    assert root(720) * slope * (1 + 2 * B) / 3 < 11
    assert B * (1 + 4 * frac(q) * root(H**2 + N**2)) < 1
    for j, a, cap in [
        (1, root(6 * N**2 + F(121, 60)), 1),
        (2, root(24 * N**2 + F(121, 6)), 2),
    ]:
        assert 3 * frac(m) * B * a / low(F(".75") ** j) < cap
    print("PASS enlarged complex chart and bounds shared with zero_disk", flush=True)


def ray(i):
    return [list(map(frac, f)) for f in line(i, ORDER, with_mean=True)]


def jets():
    # Reuse the order-zero recurrence. Interpolate only once after parallel rays.
    with get_context("spawn").Pool(8) as pool:
        rows = pool.map(ray, range(ORDER + 1), chunksize=1)
    vals = [
        [P([Q(v.numerator, v.denominator) for v in row]) for row in x] for x in rows
    ]
    for f in range(3):
        for k in range(1, ORDER + 1):
            if k % 2 != f % 2:
                assert all(not v[f][k] for v in vals)
                continue
            out, bas = ZERO, ONE
            for i in range(k + 1):
                out += (vals[i][f][k] - out(i)) * bas / bas(i)
                bas *= P([-i, 1])
            assert all(out(i) == v[f][k] for i, v in enumerate(vals))
            yield f, k, [frac(out[i]) for i in range(k + 1)]


def monomial(i, j):
    if i < 0 or j < 0:
        return 0
    if i * j == 0:
        return 1
    return root(F(i, i + j) ** i * F(j, i + j) ** j)


def geometry(rows):
    norms = [{}, {}, {}]
    hess = [{}, {}, {}]
    for f, k, row in rows:
        if k == 2:
            zz, sz, ss = 7 * row[0], row[1], 3 * row[2]
            for cap, sgn in (
                [(F("-3.2"), 1), (F("-18"), -1)] if f == 0 else [(F(".12"), 1)]
            ):
                assert sgn * (cap - ss) > 0 and (cap - ss) * (cap - zz) > 21 * sz**2 / 4
        if k == 1:
            assert f == 1 and row == [0, -2 * frac(q) / 3]
            assert 2 * frac(q) / root(3) > F(".74")
        co = [abs(a) * root(3) ** i * root(7) ** (k - i) for i, a in enumerate(row)]
        norms[f][k] = sum(a * monomial(i, k - i) for i, a in enumerate(co))
        if k >= 3 and f != 2:
            ss = sum(a * i * (i - 1) * monomial(i - 2, k - i) for i, a in enumerate(co))
            sz = sum(
                a * i * (k - i) * monomial(i - 1, k - i - 1) for i, a in enumerate(co)
            )
            zz = sum(
                a * (k - i) * (k - i - 1) * monomial(i, k - i - 2)
                for i, a in enumerate(co)
            )
            hess[f][k] = max(ss, zz) + sz
    for f, co in enumerate(norms):
        assert set(co) == set(range(1 if f == 1 else 2, ORDER + 1, 2))
        assert sum(v * R**k for k, v in co.items()) < (1, F(".5"), F(".045"))[f]
    print(
        "PASS degree",
        ORDER,
        "on",
        ORDER + 1,
        "rays and complex monomial bounds",
        flush=True,
    )
    major = (10**8 + 1, 1, F(".21"))

    def tail(f, r):
        return (
            sum(v * r ** (k - 2) for k, v in norms[f].items() if k >= 3)
            + major[f] * (r / R) ** (ORDER + 1) / r**2
        )

    r = F(".196")
    for cap, y in [(".2", ".165"), (".128", ".151")]:
        cap, y = F(cap), F(y)
        assert F(".12") + tail(2, r) < cap
        fac = 1 + B * (cap * r * r + 3 * F(".068"))
        assert (3 * B**2 - fac * F(75, 44) * B * cap) * y * y > fac * EPS * F("1.01")
        r = y
    assert F("3.2") - tail(0, r) > 3
    r = F(".128")
    assert 3 * r**2 > EPS / B**2
    print("PASS capture to .165, .151 and .128", flush=True)
    e = F(".003")
    for f, cap in enumerate([F("1.6"), F(".22")]):
        drift = 2 * major[f] * ((r + e) / R) ** (ORDER + 1) / e**2
        drift += sum(v * r ** (k - 2) for k, v in hess[f].items())
        assert drift < cap
    assert F(".74") - F(".22") * r > F(".71")
    assert F("4.8") / (F("37.6") * r) > F(".22") / F(".71")
    print("PASS curvature and slope extrema. Angular cutoff", frac(seed) * (1 - EPS))


if __name__ == "__main__":
    bounds()
    wide.STEPS = STEPS
    for i in range(len(STEPS)):
        wide.matrix(i)
    operators()
    chart()
    geometry(jets())
