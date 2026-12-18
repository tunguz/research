"""Single positive-jet chart for the remaining all-angle threshold search.

No flags check the domain and local tests only. --depth h limits each path
to h rounds of subdivision. --complete runs the mathematical search, whose
practical cost on the entire remaining region is unknown.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256

from accelerate_band import rows
import effective_enclosures as old
from flint import ctx

LOW, HIGH = Q(7, 16384), Q(21, 512)
# Endpoint integers in units 1/512 for all three jets.
UNIT = 512
LO, HI = int(LOW * 2**26), int(HIGH * 2**26)
EXPECTED = (
    22150,
    10990930,
    "61d782015b37866ac9519f7986b84fe5a8a35e72f9c8866e6f7d9107e1f3c15a",
)


def k(m):
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def initial():
    """Inward rounding would lose cells. Expand both ends to grid planes."""
    roots = []
    for i, j, l, h in rows():
        a, b = max(1, 2 * i), 2 * i + 2
        c, d = max(1, 4 * j), 4 * j + 4
        if b + d <= 4:
            continue
        # For 512 D use H>224/512, g+D>4/512 and LO<2^26 K<HI.
        u = max(1, l, 224 - d, 4 - b, LO // (b * d))
        v = min(h, (HI + a * c - 1) // (a * c))
        if u < v:
            roots.append((a, b, c, d, u, v))
    return roots


def box_of(root):
    return [(Q(x, UNIT), Q(y, UNIT)) for x, y in zip(root[::2], root[1::2])]


def bracket(target, bits):
    """Find adjacent dyadics enclosing the decreasing inverse, exactly."""
    scale = 1 << bits
    a, b = 45 * (scale // 128), scale // 2
    # k(t/scale) = 8 t³(scale-t)²(scale-2t)/scale^6.
    right = target.numerator * scale**6
    while a + 1 < b:
        t = (a + b) // 2
        if 8 * t**3 * (scale - t) ** 2 * (scale - 2 * t) * target.denominator >= right:
            a = t
        else:
            b = t
    return Q(a, scale), Q(b, scale)


def bounds(box, level):
    (g0, g1), (p0, p1), (d0, d1) = box
    if g1 + p1 <= Q(1, 128) or g1 + d1 <= Q(1, 128) or p1 + d1 <= Q(7, 16):
        return None
    lo, hi = max(LOW, 2 * g0 * p0 * d0), min(HIGH, 2 * g1 * p1 * d1)
    if lo > hi:
        return None
    bits = 24 + level
    return bracket(hi, bits)[0], bracket(lo, bits)[1]


def near_affine(g, P, D, S, m):
    """True means both necessary alternatives have been excluded."""
    if not abs(S) < old.dyadic(-22):
        return False
    a = 3 * m - 1
    eps = a * a / 50000
    constant = (
        3 * g < 1
        or abs(P - 2 * g * (1 - g)) > 5 * eps
        or abs(D - 2 * g * (1 - g) * (1 - 2 * g)) > 8 * eps
        or 2 * a * abs(g - m) > 9 * eps
    )
    r = (1 - 3 * g) / 2
    rho = 11 * old.dyadic(-18) if abs(S) < old.dyadic(-25) else old.dyadic(-7)
    double = (
        3 * g > 1
        or 3 * r < a
        or abs(P - (1 + g) ** 2 / 4) > rho * r * r
        or abs(D - (1 - g) ** 3 / 2) > 2 * rho * r * r + eps
    )
    return constant and double


def test(box, q, level):
    inv = bounds(box, level)
    if inv is None:
        return "domain"
    g, P, D = map(old.ball, box)
    m = old.ball(inv)
    S = 2 * (1 - g) * (P - g) - D
    if (
        abs(S) < old.dyadic(-60000000)
        or g * g * P > 2 * m**3 * (1 - m)
        or P * P * ((4 - 6 * g) * g - P) > 2 * g * P * D
    ):
        return "domain"
    if near_affine(g, P, D, S, m):
        return "affine"
    gamma = (3 * m - 1).sqrt()
    for first in (0, 1):
        u = old.germ(g, P, D, first, 2, 16 + level)
        if u is None or any(a.rad() > 1 for a in u):
            continue
        result = old.integrate(u, gamma, m, q, level) or old.euler(
            u, gamma, m, q, level
        )
        if result:
            return result
    return None


def priority(box):
    # Relative width controls the uncertainty in the product K.
    return max(range(3), key=lambda j: (box[j][1] - box[j][0]) / box[j][0])


def stats(roots):
    digest = sha256(repr(roots).encode()).hexdigest()
    volume = sum((b - a) * (d - c) * (v - u) for a, b, c, d, u, v in roots)
    print(len(roots), "roots, volume", Q(volume, UNIT**3), "digest", digest)
    return len(roots), volume, digest


def check_cells(roots):
    """Independent cell-by-cell check of the compressed root intervals."""
    counts = 0
    volume = 0
    packed = iter(roots)
    for i, j, l, h in rows():
        a, b = max(1, 2 * i), 2 * i + 2
        c, d = max(1, 4 * j), 4 * j + 4
        keep = []
        for k in range(l, h):
            if k < 1 or b + d <= 4 or b + k + 1 <= 4 or d + k + 1 <= 224:
                continue
            if a * c * k >= HI or b * d * (k + 1) <= LO:
                continue
            keep.append(k)
        if keep:
            assert keep == list(range(keep[0], keep[-1] + 1))
            assert next(packed) == (a, b, c, d, keep[0], keep[-1] + 1)
            counts += len(keep)
            volume += (b - a) * (d - c) * len(keep)
    assert next(packed, None) is None and counts == 1395501 and volume == EXPECTED[1]


def check():
    assert 2 * LO == LOW * UNIT**3 and 2 * HI == HIGH * UNIT**3
    assert k(Q(45, 128)) > HIGH > LOW > k(Q(1, 2))
    assert k(Q(3, 8)) > HIGH and k(Q(1023, 2048)) < LOW
    assert Q(1, 8) ** 2 / 50000 > Q(1, 2**22)
    assert Q(1, 8) ** 2 / 500000 > Q(1, 2**25)
    for x in [LOW, HIGH, (LOW + HIGH) / 2]:
        a, b = bracket(x, 64)
        assert k(b) <= x <= k(a) and b - a == Q(1, 2**64)
    roots = initial()
    assert stats(roots) == EXPECTED
    check_cells(roots)
    for root in roots:
        box = box_of(root)
        assert all(0 < x < y for x, y in box)
        for which in range(3):
            left, right = old.bisect(box, which)
            assert left[which][1] == right[which][0]
            assert left[which][0] == box[which][0] and right[which][1] == box[which][1]
        assert root[5] <= 806 and root[3] <= 1324 and root[1] <= 256
    return roots


def local():
    ctx.prec = 624
    m = Q(7, 16)
    for b, expect in [(8, "state"), (20, "cone")]:
        e = Q(1, 2 ** (2 * b + 7))
        g = m - Q(1, 2**b)
        P = 2 * m**3 * (1 - m) * (1 - Q(1, 2 ** (2 * b))) / (g * g)
        D = k(m) / (2 * g * P)
        assert test([(x - e, x + e) for x in [g, P, D]], 136, 8) == expect
    # A near-affine box outside both required tubes.
    g, P = Q(1, 4), Q(1, 3)
    D = 2 * (1 - g) * (P - g) + Q(1, 2**30)
    e = Q(1, 2**42)
    box = [(x - e, x + e) for x in (g, P, D)]
    G, p, d = map(old.ball, box)
    assert near_affine(G, p, d, 2 * (1 - G) * (p - G) - d, old.ball(bounds(box, 0)))
    print("PASS single-chart state, cone and near-affine tests")


def search(roots, limit, single):
    counts = Counter()
    largest = 0
    for root in roots:
        todo = [(0, box_of(root))]
        while todo:
            depth, box = todo.pop()
            level = depth // 3
            q = 128 + level
            ctx.prec = 4 * q + 80
            result = test(box, q, level)
            if result:
                counts[result] += 1
                largest = max(largest, q)
            elif limit is not None and level >= limit:
                counts["open"] += 1
            else:
                todo.extend(
                    (depth + 1, child) for child in old.bisect(box, priority(box))
                )
    print("Leaf counts", dict(counts))
    if counts["open"] or single:
        print("Partial search only. No all-angle threshold.")
    else:
        print("PASS full search, n >= max(10^(5*10^15),", 512 * largest, ")")
    return not counts["open"]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--depth", type=int)
    mode.add_argument("--complete", action="store_true")
    mode.add_argument(
        "--sample",
        action="store_true",
        help="Reproduce the partial level-zero trial on every hundredth root.",
    )
    parser.add_argument(
        "--root", type=int, help="Run just one root by zero-based index"
    )
    args = parser.parse_args()
    if not __debug__ or (args.depth is not None and args.depth < 0):
        parser.error("Enable assertions and use nonnegative depth.")
    data = check()
    if args.root is not None:
        if not 0 <= args.root < len(data) or (args.depth is None and not args.complete):
            parser.error("Use a valid root with --depth or --complete.")
        data = [data[args.root]]
    if args.sample:
        if not search(data[::100], 0, True):
            raise SystemExit(2)
    elif args.depth is None and not args.complete:
        old.selftest()
        local()
    elif not search(data, args.depth, args.root is not None):
        raise SystemExit(2)
