"""Order-zero prescribed slopes on the upper quarter of the angular range.

Run from the project root. See README.md here for the continuation argument.
"""

from fractions import Fraction as F
from pathlib import Path
import sys

from flint import arb, fmpq, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import zero_radial as r

if not __debug__:
    raise RuntimeError("Enable assertions")

# These parameters must also be set when a worker starts a new interpreter.
r.D = 46
r.S = 10**70
r.R = F(2)
DS, DZ = F(7, 1000), F(4, 1000)

# Closed rectangles with |s| and |z| radii in thousandths, nested on each axis.
RECTANGLES = [
    (350, 345),
    (400, 334),
    (450, 328),
    (480, 320),
    (500, 315),
    (520, 311),
    (540, 306),
    (560, 301),
    (575, 296),
    (590, 292),
    (605, 287),
    (620, 282),
    (635, 276),
    (650, 270),
    (665, 263),
    (680, 256),
    (695, 248),
    (710, 239),
    (725, 229),
    (740, 218),
    (755, 203),
    (770, 186),
    (785, 161),
    (800, 121),
]


def ray_with_mean(t):
    """Supply the mean of E in place of J in the radial interpolation."""
    k, _, e, w = r.line(t, r.D, with_fields=True)
    return [
        [r.frac(k[i]) for i in range(r.D + 1)],
        [r.frac(r.mean(p)) for p in e],
    ], [[list(map(r.frac, row)) for row in u] for u in (e, w)]


def operators():
    # The two F bounds are proved in the accompanying note and ZERO_BLOCKS.
    ops = r.system(r.Z.operators())
    c, g = 66, 60
    assert (F(c, g) * F(9, 14) + F(6, g) * 3 * r.B) ** 2 / 3 + F(4 * c, 3 * g * g) * F(
        9, 14
    ) ** 2 < F(".49") ** 2
    ops[-8] = [
        (a, b, min(c, r.top(F(".49") if a == 1 else F(".67"))) if b == 8 and a else c)
        for a, b, c in ops[-8]
    ]
    return ops


def scale(x):
    return arb(fmpq(x.numerator, x.denominator))


def coefficients(pol):
    result = []
    for n, row in enumerate(pol):
        assert n % 2 == 0 or not any(row)
        for a, value in enumerate(row):
            if not value:
                continue
            b = n - a
            result.append((a, b, scale(value) * arb(3**a * 7**b).sqrt()))
    return result


# Function, gradient and Hessian entries in real s,z coordinates.
INDICES = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))


def diff(pol):
    def factor(a, i):
        return (a if i else 1) * (a - 1 if i == 2 else 1)

    return [
        [
            (a - i, b - j, c * factor(a, i) * factor(b, j))
            for a, b, c in pol
            if a >= i and b >= j
        ]
        for i, j in INDICES
    ]


def evalpoly(pol, err, s, z, n):
    u = [arb(1)]
    v = [arb(1)]
    for _ in range(r.D):
        u.append(u[-1] * s)
        v.append(v[-1] * z)
    return [
        sum((c * u[a] * v[b] for a, b, c in p), arb(0)) + e
        for p, e in zip(pol[:n], err[:n])
    ]


def box(lo, hi):
    assert lo <= hi
    return scale(lo).union(scale(hi))


def errors(e):
    # The polydisk radii exceed each real rectangle by DS,DZ.
    assert e >= 0
    return [
        box(-e, e) * scale(F(2 if max(i, j) == 2 else 1, 1) / DS**i / DZ**j)
        for i, j in INDICES
    ]


def run():
    ctx.prec = 96
    r.ray = ray_with_mean
    phi, h, terms = r.coeffs()
    assert h[0] == [0] and phi[0] == [0]
    ops = operators()
    energy = r.energy()
    ppol, hpol = [diff(coefficients(pol)) for pol in (phi, h)]
    print(
        "degree",
        r.D,
        "    1000s  1000z    edge cells    interior cells    Phi tail in 1e-9",
        flush=True,
    )
    total = [0, 0]
    threshold = arb(1) / 2
    affine = [(arb(i) / 10000).exp() for i in (5757, 5759)]
    extreme = [(arb(i) / 10000).exp() for i in (6058, 6060)]
    prev = F(0)
    for idx, (i, jj) in enumerate(RECTANGLES):
        s, z = F(i, 1000), F(jj, 1000)
        nxt = F(RECTANGLES[idx + 1][1], 1000) if idx + 1 < len(RECTANGLES) else F(0)
        assert prev < s and 0 <= nxt < z
        u, v = s + DS, z + DZ
        # R=2 scales the direction to length <=1 for the coefficient bound.
        assert u**2 + v**2 < r.R**2
        rows = r.limits(terms, u / r.R, v / r.R)
        dx, dw = r.close(rows, ops, v / r.R)
        loss = r.series_tail(rows, dx, dw, v / r.R, energy)
        pe = errors(loss)
        he = errors(F(dx[0], r.S))
        cells = [0, 0]

        def edge(a, b, c, d, k=0):
            assert a == b or c == d
            u, v = box(a, b), box(c, d)
            level = evalpoly(ppol, pe, u, v, 1)[0] * 25 / 196 + 1
            if level < arb(3) / 4:
                cells[0] += 1
                return
            assert k < 16, (i, jj, a, b, c, d, level)
            if a < b:
                m = (a + b) / 2
                edge(a, m, c, d, k + 1)
                edge(m, b, c, d, k + 1)
            else:
                m = (c + d) / 2
                edge(a, b, c, m, k + 1)
                edge(a, b, m, d, k + 1)

        def cover(a, b, c, d, k=0):
            s, z = box(a, b), box(c, d)
            q = arb(9) / 14
            h, hs, hz, hss, hsz, hzz = evalpoly(hpol, he, s, z, 6)
            H = 1 - q * h
            D = H + q * s * hs
            if H > threshold and D > threshold:
                # ds/dz and d^2s/dz^2 at fixed s/H.
                v = -q * s * hz / D
                w = -q * s * (hzz + v * (2 * hsz + v * hss)) / D
                f, fs, fz, fss, fsz, fzz = evalpoly(ppol, pe, s, z, 6)
                ok = fzz + v * (2 * fsz + v * fss) + fs * w < -10
                if ok and (f * 25 / 196 + arb(1) / 4).contains(0):
                    # Restrict attention to the lower edge of the K band.
                    # s>=0 here, hence k_L/k_R=exp(|J|) on solutions.
                    t = q * s / arb(3).sqrt()
                    if c <= 0 <= d or (fz + fs * v).contains(0):
                        ok = H > t
                        if ok:
                            ratio = (H + t) / (H - t)
                            if c <= 0 <= d:
                                ok = ok and affine[0] < ratio < affine[1]
                            if (fz + fs * v).contains(0):
                                ok = ok and extreme[0] < ratio < extreme[1]
                if ok:
                    cells[1] += 1
                    return
            assert k < 35, (i, jj, a, b, c, d, H, D)
            if b - a > d - c:
                m = (a + b) / 2
                cover(a, m, c, d, k + 1)
                cover(m, b, c, d, k + 1)
            else:
                m = (c + d) / 2
                cover(a, b, c, m, k + 1)
                cover(a, b, m, d, k + 1)

        for sign in (-1, 1):
            edge(prev, s, sign * z, sign * z)
            edge(s, s, min(sign * z, sign * nxt), max(sign * z, sign * nxt))
        cover(prev, s, -z, z)
        print(
            f"PASS       {i:5d} {jj:6d} {cells[0]:12d} {cells[1]:17d} {-(-loss*10**9//1):17d}",
            flush=True,
        )
        total = [a + b for a, b in zip(total, cells)]
        prev = s
    print(
        "PASS all",
        len(RECTANGLES),
        "rectangles,",
        total[0],
        "boundary leaves,",
        total[1],
        "interior leaves",
    )
    print(
        "PASS boundary below 3 K0/4, H and D above 1/2, fixed-ratio second derivative below -10"
    )
    print(
        "PASS at 3 K0/4: affine mark between .5757 and .5759, maximum between .6058 and .6060"
    )


if __name__ == "__main__":
    run()
