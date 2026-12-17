"""Validated search for an all-angle order cutoff. No full search is claimed.

With no switches, run small reproducible regression cases. --depth N stops
after N uniform subdivision rounds. --complete is the mathematical search,
whose cost on the full domain may be prohibitive. See effective_enclosures.md.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from flint import arb, ctx
from effective_germ import germ, margins

# Coordinates R_f, G, a, L, p and their variations in physical time.
# Every row consists of a constant, a linear part and ordered products.
QUAD = (
    ((-1, 0, 0),),
    ((1, 1, 2),),
    ((-1, 0, 2),),
    ((1, 3, 4), (-3, 3, 2)),
    ((1, 0, 4), (-1, 4, 4), (3, 4, 2), (-3, 2, 2)),
)


def dyadic(e):
    return arb((1, e))


def finite(v):
    return all(t.is_finite() for t in v)


def norm(v):
    return max(t.abs_upper() for t in v)


def fail_state(u, m):
    r, G, a, L, p = u[:5]
    return (
        p < 0
        or (r < 0 and 2 * r * r > 1)
        or G * G * G * L > 2 * m * m * m * (1 - m)
        or G < 0
        or L < 0
    )


def transverse(u, d, m):
    # Row one of MID_CONE, holding the angular root fixed.
    r, G, a, L, p, dr, dG, da, dL, dp = u
    if not (G > 0 and L > 0):
        return False
    z = d * d
    alpha = 3 * m / (4 - 2 * m)
    beta = alpha * alpha / 6 + arb(1) / 8
    t = (2 - 4 * m) / (4 - 2 * m)
    w = (L / (2 - 2 * m)).log()
    v = 3 * (G / m).log() + w
    if not -10 * v < 3 * z:
        return False
    e = -(w + t * v) / 3
    et = -((1 + t) * p - 3 * a) / 3
    k = arb(2).sqrt() * (beta * v - alpha * e).exp()
    R = k * (r + alpha * et - beta * p) / d
    if not (5 * R > 4 and 4 * R < 5):
        return False

    def sq(x, y):
        return (6 - 8 * m) * x * x + y * y + d * R * x * y

    if not 25 * sq(e, k * et) < z * z:
        return False
    dv = 3 * dG / G + dL / L
    de = -(dL / L + t * dv) / 3
    det = -((1 + t) * dp - 3 * da) / 3
    dc = alpha * de - beta * dv
    dR = k * (dr + alpha * det - beta * dp) / d - R * dc
    dP = k * (dp - p * dc) / (d * z)
    return (
        dP * dP > 0
        and 16 * dR * dR < 9 * dP * dP
        and 25 * sq(de, k * (det - et * dc)) < 4 * z * z * dP * dP
    )


def convolution(x, y, n):
    return sum(x[j] * y[n - j] for j in range(n + 1))


def step(u, h, degree=16):
    """Return a Taylor enclosure at time h, or None if the tail test fails."""
    # Homogeneous tangent rescaling after padding. Only its line matters.
    length = max(arb(1), norm(u[5:]))
    a = [[v if i < 5 else v / length] for i, v in enumerate(u)]
    b = [max(arb(1), norm(u[:5]))]
    for n in range(degree):
        r, G, A, L, p, dr, dG, da, dL, dp = (x[n] for x in a)
        zero = arb(0)
        rhs = [
            (3 * G - (n == 0)) / 2,
            zero,
            G + L / 2 - (n == 0),
            zero,
            zero,
            3 * dG / 2,
            zero,
            dG + dL / 2,
            zero,
            zero,
        ]
        for i, row in enumerate(QUAD):
            for c, j, k in row:
                rhs[i] += c * convolution(a[j], a[k], n)
                rhs[i + 5] += c * (
                    convolution(a[j + 5], a[k], n) + convolution(a[j], a[k + 5], n)
                )
        y = [v * h / (n + 1) for v in rhs]
        if not finite(y):
            return None
        b.append(norm(y))
        for x, v in zip(a, y):
            x.append(v)
    # Sup norm per coefficient, summed over degrees. The p row has
    # bilinear sum 1+1+3+3=8, doubled for the tangent.
    B = sum(b)
    residual = 2 * b[-1] + 16 * sum(
        b[i] * sum(b[degree - i :]) for i in range(degree + 1)
    )
    radius = 2 * (h * residual / (degree + 1)).abs_upper()
    if not (2 * h * (2 + 32 * (B + radius)) < degree + 1):
        return None
    err = arb(0, radius)
    result = tuple(sum(x) + err for x in a)
    return result if finite(result) else None


def integrate(u, d, m, q, level):
    # A corrected orbit and direction are inside these independent balls.
    if u is None or not finite(u):
        return None
    pad = arb(0, dyadic(-q))
    u = tuple(x + pad for x in u)
    shift = 4 + ((level // 32 + 1).bit_length() - 1)
    # The mandatory resolution improves without bound. Allow shorter
    # steps locally, with at most four additional halvings.
    ticks = 0
    while True:
        if fail_state(u, m):
            return "state"
        if transverse(u, d, m):
            return "cone"
        if ticks >= (8 + level) * (1 << (shift + 4)):
            return None
        for halving in range(5):
            v = step(u, dyadic(-shift - halving))
            if v is not None:
                u = v
                ticks += 1 << (4 - halving)
                break
        else:
            return None


def field(u):
    r, G, a, L, p, dr, dG, da, dL, dp = u
    return (
        (3 * G - 1) / 2 - r * r,
        G * a,
        G - 1 + L / 2 - r * a,
        L * (p - 3 * a),
        r * p - p * p + 3 * p * a - 3 * a * a,
        3 * dG / 2 - 2 * r * dr,
        dG * a + G * da,
        dG + dL / 2 - dr * a - r * da,
        dL * (p - 3 * a) + L * (dp - 3 * da),
        dr * p + (r - 2 * p + 3 * a) * dp + (3 * p - 6 * a) * da,
    )


def euler_step(c, r, h):
    B = (1 + norm(c)).abs_upper()
    F = (1 + 2 * B + 16 * B * B).abs_upper()
    J = (2 + 32 * B).abs_upper()
    if not (2 * r < 1 and 2 * h * F < 1):
        return None
    endpoints = tuple(x + h * y for x, y in zip(c, field(c)))
    if not finite(endpoints):
        return None
    c = tuple(x.mid() for x in endpoints)
    rounded = max(x.rad() for x in endpoints)
    r = (r + h * J * (r + h * F) + rounded).abs_upper()
    if not r.is_finite():
        return None
    return c, r


def euler(u, d, m, q, level):
    """Convergent fallback. No fixed-precision radius is carried between steps."""
    if u is None or not finite(u):
        return None
    c = tuple(x.mid() for x in u)
    r = (max(x.rad() for x in u) + dyadic(-q)).abs_upper()
    shift = 5 + ((level + 1).bit_length() - 1)
    h = dyadic(-shift)
    for _ in range(((8 + level) << shift) + 1):
        v = tuple(x + arb(0, r) for x in c)
        if fail_state(v, m):
            return "state"
        if transverse(v, d, m):
            return "cone"
        nxt = euler_step(c, r, h)
        if nxt is None:
            return None
        c, r = nxt

    return None


def chart(i, j, box, q, level):
    """Enclose the chart with jets i,j largest, using gamma as third input."""
    x, y, d = box
    floor = dyadic(-41)
    if x < floor or y < floor or d < arb(81) / 1024 or 2 * d * d > 1:
        return "domain"
    if not (x > 0 and y > 0 and d > 0):
        return None
    m = (1 + d * d) / 3
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    if K < 0 or 160 * K > 7:
        return "domain"
    k = 3 - i - j
    v = [None] * 3
    v[i], v[j], v[k] = x, y, K / (2 * x * y)
    g, P, D = v
    if v[k] > x or v[k] > y or g > 1 or 4 * P > 11 or D > 4:
        return "domain"
    S = 2 * (1 - g) * (P - g) - D
    if (
        abs(S) < dyadic(-60000000)
        or g * g * P > 2 * m**3 * (1 - m)
        or P * P * ((4 - 6 * g) * g - P) > K
    ):
        return "domain"
    for first in (i, j):
        u = germ(g, P, D, first, k, 16 + level)
        if u is None or any(a.rad() > 1 for a in u):
            continue
        test = integrate(u, d, m, q, level) or euler(u, d, m, q, level)
        if test:
            return test
    return None


def ball(bounds):
    a, b = bounds

    def val(x):
        return arb(x.numerator) / x.denominator

    return val((a + b) / 2) + arb(0, val((b - a) / 2))


def initial(i, j):
    limits = (1, Fraction(11, 4), 4)
    return [(Fraction(1, 2**41), Fraction(limits[k])) for k in (i, j)] + [
        (Fraction(81, 1024), Fraction(3, 4))
    ]


def bisect(box, axis):
    a, b = box[axis]
    mid = (a + b) / 2
    for pair in [(a, mid), (mid, b)]:
        yield box[:axis] + [pair] + box[axis + 1 :]


def search(limit):
    # Iterative DFS, no recursion limit. At level h the boxes have
    # been bisected h times in each coordinate. Stop only on a proof.
    counts = Counter()
    largest = 0
    for i, j in combinations(range(3), 2):
        todo = [(0, initial(i, j))]
        while todo:
            depth, box = todo.pop()
            level = depth // 3
            q = 128 + level
            ctx.prec = 4 * q + 80
            outcome = chart(i, j, tuple(map(ball, box)), q, level)
            if outcome:
                counts[outcome] += 1
                largest = max(largest, q)
            elif limit is not None and depth >= 3 * limit:
                counts["open"] += 1
            else:
                todo.extend((depth + 1, part) for part in bisect(box, depth % 3))
        print("chart", i, j, "cumulative", dict(counts), flush=True)
    if counts["open"]:
        print("INCOMPLETE. No all-angle threshold.")
        return False
    print("PASS all three charts, n >= max(10^(5*10^15),", 512 * largest, ")")
    return True


def selftest():
    ctx.prec = 592
    margins()
    assert max(sum(abs(c) for c, _, _ in row) for row in QUAD) == 8
    d = arb(1) / 2
    m = (1 + d * d) / 3
    # A homogeneous orbit with the derivative in its radial velocity.
    u = (arb(1), m, arb(0), 2 - 2 * m, arb(0), arb(1), *(arb(0) for _ in range(4)))
    for shift in [9, 10, 12]:
        h = dyadic(-shift)
        a = d / arb(2).sqrt()
        e = (2 * a * h).exp()
        den = a * (e + 1) + (e - 1)
        exact = (
            a * (a * (e - 1) + (e + 1)) / den,
            *u[1:5],
            4 * a * a * e / den**2,
            *u[6:],
        )
        v = step(u, h)
        assert v and all(w.contains(z.mid()) for w, z in zip(v, exact))
        c, r = euler_step(tuple(x.mid() for x in u), max(x.rad() for x in u), h)
        assert all((w + arb(0, r)).contains(z.mid()) for w, z in zip(c, exact))
    print("PASS Riccati state and tangent, Taylor and Euler")
    # Genuine three-dimensional boxes, the second touching K=0.
    for d in [arb(1) / 2, arb(2).sqrt() / 2]:
        m = (1 + d * d) / 3
        for b, expected in [(8, "state"), (20, "cone")]:
            eps = arb(0, dyadic(-2 * b - 6))
            g = m - dyadic(-b)
            P = 2 * m**3 * (1 - m) * (1 - dyadic(-2 * b)) / (g * g)
            outcome = chart(0, 1, (g + eps, P + eps, d + eps), 136, 8)
            assert outcome == expected, outcome
        print("PASS two local tests at gamma near", float(d))
    for i, j in combinations(range(3), 2):
        first = initial(i, j)
        for axis in range(3):
            left, right = bisect(first, axis)
            assert left[axis][1] == right[axis][0]
            assert left[axis][0] == first[axis][0] and right[axis][1] == first[axis][1]
    assert 512 * 81 > 40 * 1024
    print("PASS partition arithmetic. This is a local check only.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--depth", type=int)
    mode.add_argument("--complete", action="store_true")
    args = parser.parse_args()
    if not __debug__ or args.depth is not None and args.depth < 0:
        parser.error("Enable assertions and use nonnegative depth.")
    if not args.complete and args.depth is None:
        selftest()
    elif not search(args.depth):
        raise SystemExit(2)
