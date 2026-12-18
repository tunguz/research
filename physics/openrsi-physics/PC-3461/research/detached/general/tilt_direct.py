"""Check a positive tilt direction on the upper angular bands. See tilt_direct.md."""

import sys
from pathlib import Path

from flint import arb as B, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import one_disk
from even_disk_jets import line as volume
from odd_extend_jets import ONE, Q, X, ZERO, line as phase

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

ctx.prec = 160

# n, complex radius, real radius, Cauchy margin, jet degree.
CASES = {
    0: (".197", ".020", ".002", 12),
    1: (".110", ".060", ".004", 28),
    2: (".135", ".037", ".003", 16),
    3: (".056", ".022", ".003", 17),
    4: (".074", ".022", ".002", 14),
    5: (".045", ".012", ".002", 13),
    6: (".060", ".014", ".002", 12),
    7: (".034", ".0072", ".001", 11),
    8: (".025", ".0016", ".0005", 7),
    9: (".030", ".0049", ".001", 10),
    10: (".025", ".0016", ".0005", 7),
    11: (".023", ".0036", ".0008", 10),
    12: (".025", ".0016", ".0005", 7),
}


def rows(n, t, d):
    if n in {0, 1, 2, 4, 6}:
        a, _, h = one_disk.line(t, d) if n == 1 else volume(n, t, d)
        return [(a[i], h[i], Q(t, 3) if i == 1 else Q(0)) for i in range(1, d + 1)]
    return list(phase(n, d, t, with_mean=True))


def polynomials(n, d):
    values = [rows(n, t, d) for t in range(d + 1)]
    for k in range(1, d + 1):
        for j in [0, 1, 2]:
            if j == 0 and k > 2:
                continue
            p, basis = ZERO, ONE
            for i in range(k + 1):
                p += (values[i][k - 1][j] - p(i)) * basis / basis(i)
                basis *= X - i
            assert p.degree() <= k
            assert all(p(i) == v[k - 1][j] for i, v in enumerate(values))
            yield j, k, p


def ball(b):
    return B(0, b.abs_upper())


def direction(n, polys, axial):
    Rs, rs, es, d = CASES[n]
    R, r, e = map(B, (Rs, rs, es))
    l = n + 3
    b = B(10) / (3 * l * (l + 1) - 8)
    q = 1 - b
    m = q / 3
    a = B(3).sqrt()
    z = B(2 * l + 1).sqrt()
    H, I = [B(0)] * 3, [B(0)] * 3
    # Uniform complex bound 1 on each of H and I.
    price = [B(0), B(1), B(1)]
    for j, k, p in polys:
        if j == 0:
            assert k > 1 or p[1] == 0
            if k == 2:
                second = 2 * (2 * l + 1) * B(p[0]) if axial else 6 * B(p[2])
            else:
                g = B(p[0]) * z
            continue
        out = H if j == 1 else I
        for i in range(k + 1):
            t = B(p[i]) * a**i * z ** (k - i)
            price[j] += abs(t) * R**k
            mult = k - i if axial else i
            for v in range(min(2, mult) + 1):
                out[v] += t if k == v else ball(t * r ** (k - v))
                t *= mult - v
    assert r + e < R
    for j, u in [(1, H), (2, I)]:
        err = price[j] * ((r + e) / R) ** (d + 1)
        for v, c in enumerate([1, 1 / e, 2 / e**2]):
            u[v] += ball(err * c)
    assert axial or I[1] > 0
    if n in {0, 1, 2, 4, 6}:
        drift = B({0: ".1", 1: ".5", 2: ".25", 4: ".4", 6: ".4"}[n])
        assert second + drift < 0
        floor = B(".98")
        grad = B(".746") if n == 1 else B(0)
        assert 1 - b**2 * (grad * r + 20 * r * r) > floor
        logKss = b**2 * (second + ball(drift)) / (1 + ball(B(".02"))) - ball(
            (b**2 * (grad + 40 * r) / floor) ** 2
        )
    else:
        logKss = (second + ball(B(2))) * b**2
    factor = q / (1 - q * H[0])
    y = factor * I[0]
    ys = factor * (I[1] + y * H[1])
    yss = factor * (I[2] + 2 * ys * H[1] + y * H[2])
    assert abs(y) < 1 and (axial or ys > 0)
    slope = 2 * ((1 + y * y) * ys * ys / (1 - y * y) ** 2 + y * yss / (1 - y * y))
    M = m * (1 + b * H[0])
    u = b * q * I[0]
    assert 1 - 2 * M > 0 and M > abs(u)
    c = (
        1 / M
        + 2 * M / (M * M - u * u)
        - 2 / (1 - 2 * M)
        - 2 * (1 - M) / ((1 - M) ** 2 - u * u)
    )
    j = -2 * u * (1 / (M * M - u * u) + 1 / ((1 - M) ** 2 - u * u))
    aff = c * m * b * H[2] + j * b * q * I[2]
    for sg in [-1, 1]:
        for v, dv in [
            (M + sg * u, m * b * H[1] + sg * b * q * I[1]),
            (1 - M + sg * u, -m * b * H[1] + sg * b * q * I[1]),
        ]:
            assert v > 0
            aff -= (dv / v) * (dv / v)
    aff -= (m * b * H[1] / M) * (m * b * H[1] / M) + (
        2 * m * b * H[1] / (1 - 2 * M)
    ) * (2 * m * b * H[1] / (1 - 2 * M))
    regular = logKss - B(2).sqrt() * aff + slope
    extended = logKss - aff + slope / 2
    if axial:
        return regular / b**2, g
    assert aff < 0 and slope > 0 and regular > B(".3") and extended > B(".01")
    return regular, extended


def bounds(n):
    polys = list(polynomials(n, CASES[n][-1]))
    reg, ext = direction(n, polys, False)
    zz, g = direction(n, polys, True)
    print(
        n,
        reg.lower().str(5),
        ext.lower().str(5),
        zz.lower().str(5),
        zz.upper().str(5),
        g.str(5),
        flush=True,
    )
    assert zz > -60 and zz < -20
    if n % 2 == 1:
        assert g > 0 and (B(2).sqrt() - 1) * g * g / 60 > B("1e-5")
        assert (B(2).sqrt() - 1) * g < 20 * B(CASES[n][1])
    else:
        assert g == 0


def high():
    for b, r, R in [
        (B(".0124"), B(".0054"), B(".019")),
        (B(".00009"), B(".0022"), B(".005")),
    ]:
        assert 2 * (1 - b) / B(3).sqrt() - 20 * r > 1
        assert (B("1.16") + 10 * r) * r < B(".007")
        tilt = B(".5") * (1 - B(".0035") ** 2) - 20 * B(".0035")
        cost = 2 * b * b * (100 + 224) / (1 - r / R) ** 2
        assert tilt - cost > B(".2") and tilt / 2 - cost > B(".01")


def axial(n):
    """Odd orders from 13 to 195. The tilt term is constant on s=0."""
    d = 4 if n <= 19 else 3
    R = B(".019")
    r = B(".0028" if n == 13 else ".0022" if n <= 19 else ".0019")
    l = n + 3
    b = B(10) / (3 * l * (l + 1) - 8)
    m = (1 - b) / 3
    z = B(2 * l + 1).sqrt()
    a, h = [B(0)], [B(0)]
    for k, (u, v, w) in enumerate(rows(n, 0, d), 1):
        assert w == 0
        a.append(B(u) * z**k)
        h.append(B(v) * z**k)
    g = a[1]
    assert g > 0

    def dzz(radius):
        x = radius / R

        def tail(v):
            return 2 / (1 - v) ** 3 - sum(
                j * (j - 1) * v ** (j - 2) for j in range(2, d + 1)
            )

        def deriv(p, v):
            c = 0
            for i in range(v, d + 1):
                u = p[i]
                for j in range(v):
                    u *= i - j
                c += u if i == v else ball(u * radius ** (i - v))
            t = [
                x ** (d + 1) / (1 - x),
                x**d * ((d + 1) - d * x) / (1 - x) ** 2,
                tail(x),
            ][v]
            M = 14 if p is h else 100
            return c + ball(M * R ** (2 - v) * t)

        H, dH, ddH = [deriv(h, i) for i in range(3)]
        M = m * (1 + b * H)
        c = 3 / M - 2 / (1 - M) - 2 / (1 - 2 * M)
        dc = -3 / M**2 - 2 / (1 - M) ** 2 - 4 / (1 - 2 * M) ** 2
        bzz = c * m / b * ddH + dc * m * m * dH * dH
        azz = 2 * a[2] + ball(B("2.35")) if radius is r or d == 3 else deriv(a, 2)
        return azz - B(2).sqrt() * bzz

    assert dzz(r) < 0
    u = B(".00082")
    assert 15 * u * u > B("1e-5")
    curvature = -dzz(u)
    lo = (B(2).sqrt() - 1) * g / curvature.upper()
    hi = (B(2).sqrt() - 1) * g / curvature.lower()
    assert curvature > 0 and hi < u
    if n == 13:
        assert g * lo > B("1e-5")
    else:
        assert g * hi + B("17.5") * hi * hi < B("1e-5")
    if n in (13, 15, 17, 19, 21, 195):
        print(
            n,
            "g",
            g.str(6),
            "curvature",
            curvature.lower().str(6),
            curvature.upper().str(6),
            "lo",
            lo.str(6),
            "hi",
            hi.str(6),
            flush=True,
        )


def even(n):
    # Bound the central Hessian of H by maximum row sum.
    for j, k, p in polynomials(n, 2):
        if j == 1 and k == 2:
            v = 2 * n + 7
            cross = abs(B(p[1])) * B(3 * v).sqrt()
            assert abs(2 * v * B(p[0])) + cross < B(".36")
            assert abs(6 * B(p[2])) + cross < B(".36")


def estimates():
    for R, H, I, b, target in [
        (".019", "14", "3", ".0124", "1.3"),
        (".005", "6", "1.81", ".00009", ".15"),
    ]:
        R, H, I, b, target = map(B, (R, H, I, b, target))
        change = 24 * b * H * R**2
        error = (
            5 * H**2 * R**2
            + 12 * I * (B("1.156") + I * R) * R
            + change * B(".65") ** 2
            + 144 * b**2 * B(".65") ** 4 * R**2
        )
        assert b * H * R**2 < B(".0001") and 2 * B("11.25") / B(".9999") ** 3 < 24
        assert error < target
    x = B(".09")
    assert B("3.425") * (x * B(".019")) ** 2 > B("1e-5")
    tail = 2 / (1 - x) ** 3 - 2 - 6 * x
    C = B("7.51") * (B(".36") + 14 * tail) + B("1.3") * tail
    assert 35 + B("1.415") * (8 + C) < 70 and 30 - B("1.415") * C > 8
    x = B(".44")
    assert 2 * (1 + x) / (1 - x * x) ** 2 < B("4.44")
    assert (2 + 9 * B("1.334") + 9 * B(".667")) / 2 + B(".578") * B("4.34") < B("12.6")
    assert (
        B("1.28") / (3 * B(".9999"))
        + B(".29") * B(".4") * B(".75") * B("12.6")
        + 1 / B(6).sqrt()
        < 2
    )
    C = B(".415") * B("7.51") * (4 + B(".33") * B("4.44")) + (
        B(".45") + B("1.415") * B(".15")
    ) * B("4.44")
    assert 30 + 8 * B("1.415") + C < 70 and 30 - C > 10
    r = B(".0022")
    assert 2 * B(".0124") ** 2 * 70 + 10 * r < B(".044")
    assert 2 * B(".044") * 70 < 8 * B(".999")
    assert B(".415") * B(".000062") < 10 * B(".000003")
    assert B(".000062") * B(".000003") + 80 * B(".000003") ** 2 < B("1e-5")


def regression():
    for n in (3, 8, 13, 20):
        for t in (0, 1, -2):
            d = 5
            q = 1 - Q(10, 3 * (n + 3) * (n + 4) - 8)
            old = list(phase(n, d, t))
            new = list(phase(n, d, t, with_mean=True))
            assert old == [a for a, _, _ in new]
            # First and zeroth moments recover both slopes.
            ratio = list(phase(n, d, t, ratio=True))
            for sign in (-1, 1):
                u = [1] + [-q * (h + sign * i) for _, h, i in new]
                if sign == -1:
                    left = u
                else:
                    right = u
            # Cross multiply d log(right / left).
            from odd_maximum import P

            l, r = P(left), P(right)
            err = (
                P([0] + ratio).derivative() * l * r
                - r.derivative() * l
                + l.derivative() * r
            )
            assert all(err[i] == 0 for i in range(d))


if __name__ == "__main__":
    high()
    estimates()
    regression()
    for n in map(int, sys.argv[1:]) if len(sys.argv) > 1 else range(197):
        assert 0 <= n <= 196
        (bounds if n < 13 else axial if n % 2 else even)(n)
    print("PASS")
