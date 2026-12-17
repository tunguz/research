"""Continuous negative-S blocks via the degree-five finite flow."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import isfinite
from subprocess import run
from tempfile import TemporaryDirectory

import scale_flow as sf
import finite_transport as f
from finite_transport import (
    A,
    Jet,
    around,
    zero,
    upper,
    root,
    canonical,
    components,
    budget_for,
    ctx,
)

n = 5
mons = sf.indices(n, 2)


def physical(chart, q, box, w):
    g, p, d, rx, ry, rt, steps, *coeff = chart
    gaps = [A(l) - x.abs_upper() for l, x in zip((rx, ry, rt), box)]
    assert all(x > 0 for x in gaps)
    alpha = max((abs(v) / l).abs_upper() for v, l in zip(w, gaps))
    z = [Jet(x, v) for x, v in zip(box, w)]
    x, y, t = z
    stack = []
    for u in z:
        row = [Jet(1)]
        for i in range(n):
            row.append(row[-1] * u)
        stack.append(row)
    mon = [stack[0][i] * stack[1][j] * stack[2][k] for i, j, k in mons]
    G = (1 + x / 2) * g
    P = y + p
    D = t + d + sum((v * c for v, c in zip(mon, coeff) if c), Jet(0))
    K = G * P * D * 2

    def model(row):
        mid, err, *co = map(A, row)
        poly = sum((p * v for p, v in zip(mon, co)), Jet(mid))
        return poly + Jet(
            around(err), around(err * alpha), around(2 * err * alpha * alpha)
        )

    return K, [model(row) for row in q], D


def check(chart, q, rad):
    box = tuple(around(x) for x in rad)
    K, _, _ = physical(chart, q, box, zero())
    m = root(K.x)

    def data(w):
        return canonical(*physical(chart, q, box, w)[:2], m)

    V = data((A(0), A(0), A(1)))
    U = V[0].x
    R = V[1].x
    _, (_, N, _) = components(V, m, "x")

    if not (U > A("-.30") and R > A(".9") and R < A("1.1") and N < Q(1, 10)):
        return
    d = upper((3 * m - 1).sqrt())
    budget = budget_for(Q(-(-N * 200 // 1), 200), Q(-(-d * 20 // 1), 20), ".9", "1.1")
    pd, normal = components(V, m, "b")
    lower = pd.lower() - A(str(budget.linear(*normal)))
    if not lower > 0:
        return
    a, b = around(1 + box[0].abs_upper() / 2), around(1)
    U0 = data((a, b, A(0)))
    pw, co = components(U0, m, "b")
    dw = upper((abs(pw) + A(str(budget.linear(*co)))) / lower)
    tangent = around(A(str(dw)))
    G = A(chart[0]) * (1 + box[0] / 2)
    w = 2 * (1 - G)

    def dJet(w):
        return physical(chart, q, box, w)[2]

    n0 = dJet((1 + box[0] / 2, A(0), A(0))).b + tangent
    n1 = dJet((A(0), A(1), A(0))).b + tangent
    excess = upper(dJet((a, b, A(0))).c)
    if not (w - n1 > A(".9") * ((1 + w * w) * (1 + n0 * n0 + n1 * n1)).sqrt()):
        return
    # Increasing K along the stable graph at fixed pressure.
    D = dJet(zero()).x
    P = A(chart[1]) + box[1]
    if not (D + 2 * n0 > 0 and D + P * n1 > 0 and G * (P + 1 - 2 * G) + n0 > 0):
        return
    T = data((a, b, tangent))
    _, first = components(T, m, "b")
    p2, second = components(T, m, "c")
    lin = budget.linear(*second)
    quad = budget.quadratic(*first)
    result = Q(1, 2) + upper(A(str(upper(p2) + lin + quad)) / lower)
    return result + excess


def proposal(base, exe, g, p):
    g, p, d, b, c = f.proposal(base, g, p)
    a = [b, c] + [0.0] * (len(mons) - 2)
    for _ in range(3):
        chart = (g, p, d, 2**-18, 2**-18, 2**-32, 8 * 32, *a)
        row = sf.forward(exe, chart)[256][4]
        d -= row[0] / row[4]
        for k, (i, j, z) in enumerate(mons):
            if z == 0 and i + j <= 4:
                a[k] -= row[k + 2] / row[4]
    return g, p, round(d * 2**44) * 2**-44, *a


def geometry(q, rx, ry, rt, i, j):
    assert all(map(isfinite, q))
    g, p, d, *a = map(A, q)
    X, Y = around(rx), around(ry)
    G = g * (1 + X / 2)
    P = p + Y
    C = f.fit(i, j, G, P)
    # The entire outer tile shell has a signed analytic residual.
    D = C + around(2**-9)
    assert D > 0 and 2 * (1 - G) * (P - G) < D and G * G * P < A(4) / 81
    assert 0 < 2 * G * P * D < A(".043")
    # Compare our shear to the tile predictor by subtracting coefficients.
    u, v, b, h, k, l = map(A, f.table[12 * i + j])
    x = g - (i + 0.5) / 32
    y = p - (j + 0.5) / 16
    terms = {
        (1, 0): (v + 2 * h * x + k * y) * g / 2,
        (0, 1): b + k * x + 2 * l * y,
        (2, 0): h * g * g / 4,
        (1, 1): k * g / 2,
        (0, 2): l,
    }
    diff = d - f.fit(i, j, g, p)
    for c, (r, s, z) in zip(a, mons):
        if z:
            assert c == 0
        else:
            diff += (c - terms.get((r, s), 0)) * around(rx**r * ry**s)
    assert abs(diff) + rt < A(1) / 2048


def faces(exe, q, rx, ry, rt, wall):
    chart = (*q[:3], rx, ry, rt, -2 if wall else -1, *q[3:])
    res = run(
        [exe],
        input=" ".join(map(str, chart)) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    head, answer, end = res.stdout.splitlines()
    assert list(map(float, head.split())) == list(chart) and end == "end"
    label, count = answer.split() if answer.startswith("bracket ") else ("bad", None)
    assert label == "bracket" and int(count) > 0, answer
    return int(count)


def single(base, exe, region, cell, lev):
    gi, gj, pi, pj = region
    a, b, c, d = cell
    g, p = (a + b) / 2, (c + d) / 2
    # All endpoints and grid widths are dyadic.
    i, j = int(32 * g), int(16 * p)
    assert i / 32 <= a < b <= (i + 1) / 32 and j / 16 <= c < d <= (j + 1) / 16
    wall = a == gi or b == gj or c == pi or d == pj
    q = proposal(base, exe, g, p)
    ry = (d - c) / 2
    rx = ry * 4
    assert g * rx >= b - a
    cuts = (25, 27, 23, 29, 31, 21, 33) if g < 0.19 else (29, 31, 27, 33, 25, 35)
    for r in (20, 22, 24) if g < 0.165 else (22, 20, 24):
        rt = 2.0 ** (-r - 2)
        chart = (*q[:3], 2 * rx, 2 * ry, 4 * rt, 8 * max(cuts), *q[3:])
        data = sf.forward(exe, chart)
        for t in cuts:
            if 8 * t not in data:
                continue
            bound = check(chart, data[8 * t], (rx, ry, rt))
            if bound is not None and bound < 120:
                geometry(q, rx, ry, rt, i, j)
                work = faces(exe, q, rx, ry, rt, wall)
                return cell, q, rt, t, -(-bound * 1000 // 1), work, lev
    raise ValueError("no curvature bound")


def prove(base, exe, region, cell, lev=0):
    try:
        return [single(base, exe, region, cell, lev)]
    except (ValueError, KeyError, AssertionError) as e:
        if lev >= 2:
            import traceback

            return [(cell, repr(e), traceback.format_exc().splitlines()[-3:])]
    a, b, c, d = cell
    m = (a + b) / 2
    h = (c + d) / 2
    return [
        v
        for aa, bb in [(a, m), (m, b)]
        for cc, dd in [(c, h), (h, d)]
        for v in prove(base, exe, region, (aa, bb, cc, dd), lev + 1)
    ]


def worker(args):
    ctx.prec = 112
    return prove(*args)


REGIONS = [
    (1 / 8, 5 / 32, 1 / 4, 19 / 64),
    (5 / 32, 3 / 16, 1 / 4, 19 / 64),
    (3 / 16, 7 / 32, 1 / 4, 19 / 64),
]


def tasks(region):
    a, b, c, d = region
    assert all(z * 2048 == int(z * 2048) for z in (a, b))
    assert all(z * 512 == int(z * 512) for z in (c, d))
    return [
        (i / 2048, (i + 1) / 2048, j / 512, (j + 1) / 512)
        for i in range(int(a * 2048), int(b * 2048))
        for j in range(int(c * 512), int(d * 512))
    ]


def height(q, g, p):
    g0, p0, d, *a = map(A, q)
    X = 2 * (A(g) / g0 - 1)
    Y = A(p) - p0

    def power(x, n):
        z = A(1)
        for _ in range(n):
            z = z * x
        return z

    return d + sum(
        (v * power(X, i) * power(Y, j) for v, (i, j, k) in zip(a, mons) if not k), A(0)
    )


def glue(rows):
    # Represent each affine grid edge by the elementary dyadic segments
    # at the finest level. Use the two integer side labels to pair them.
    edges = {}
    area = Q(0)
    for ix, (cell, q, *_) in enumerate(rows):
        a, b, c, d = cell
        area += Q(b - a) * Q(d - c)
        for side, coord in enumerate(cell):
            i = side // 2
            scale = 2048 if i == 0 else 8192
            lo, hi = (c, d) if i == 0 else (a, b)
            assert int(scale * lo) == scale * lo and int(scale * hi) == scale * hi
            for k in range(int(scale * lo), int(scale * hi)):
                point = (
                    (coord, (k + 0.5) / scale) if i == 0 else ((k + 0.5) / scale, coord)
                )
                edges.setdefault((i, point), []).append((ix, side % 2))
    tested = set()
    for (_, pt), incident in edges.items():
        if len(incident) == 1:
            assert pt[0] in (REGIONS[0][0], REGIONS[-1][1]) or pt[1] in REGIONS[0][2:]
            continue
        (i, k), (j, l) = incident
        assert k + l == 1
        if (i, j) not in tested:
            _, q1, l1, *_ = rows[i]
            _, q2, l2, *_ = rows[j]
            assert abs(height(q1, *pt) - height(q2, *pt)) < l1 + l2, (pt, i, j)
            tested.add((i, j))
    assert area == Q(9, 2048)
    print("PASS overlap pairs", len(tested), "area", area, flush=True)


def consequences():
    """Exact interval tests at the four corners of the graph."""

    def corner(i, g, p):
        g, p = A(g), A(p)
        D = f.fit(i, 4, g, p) + around(1 / 2048)
        return 2 * (1 - g) * (p - g) - D, 2 * g * p * D

    assert corner(4, 1 / 8, 1 / 4)[0] < A("-.168")
    assert corner(6, 7 / 32, 19 / 64)[0] > A("-.163")
    assert corner(4, 1 / 8, 19 / 64)[1] < A(".0261")
    assert corner(6, 7 / 32, 1 / 4)[1] > A(".0348")
    assert (
        sha256(sf.source().encode()).hexdigest()
        == "61dc65efba40b64314b7ad2600f784ffd4e491eb254a59e50d903ed882ea45fb"
    )


def main():
    parser = ArgumentParser()
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Enable assertions and use a positive worker count")
    ctx.prec = 112
    f.consequences()
    consequences()
    with TemporaryDirectory() as folder:
        exe = sf.build(folder)
        base = f.build(folder)
        allrows = []
        with ProcessPoolExecutor(args.jobs) as pool:
            for region in REGIONS:
                group = tasks(region)
                counts = []
                for trial in pool.map(
                    worker, ((base, exe, region, z) for z in group), chunksize=2
                ):
                    counts.extend(trial)
                errors = [x for x in counts if len(x) != 7]
                if errors:
                    print("FAILED", region, len(errors), errors[:2], flush=True)
                    raise ValueError("Incomplete cover")
                print(
                    "PASS",
                    region,
                    len(counts),
                    "max |k| thousandths",
                    max(x[4] for x in counts),
                    "exterior steps",
                    sum(x[5] for x in counts),
                    "depths",
                    dict(Counter(x[-1] for x in counts)),
                    flush=True,
                )
                allrows.extend(counts)
        glue(allrows)


if __name__ == "__main__":
    main()
