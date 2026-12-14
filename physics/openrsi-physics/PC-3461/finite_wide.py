"""Extended angular and slope intervals, orders 7, 9, 11 and 13 through 196. See FINITE_WIDE.md."""

from fractions import Fraction as Q
from odd_extend_bounds import spectral, chart, common, low, root, basis, up
from odd_extend_jets import pencil, upper_sqrt
from angular_orders import seed, b
from concurrent.futures import ProcessPoolExecutor

if not __debug__:
    raise RuntimeError("Use assertions.")

WIDTH = Q(1, 100000)
SHIFT = Q(2, 7) * WIDTH
R = Q(".019")


def smaller_orders():
    import seven_bound
    import nine_bound
    import eleven_bound

    a = Q("0.3") * WIDTH
    rows = [
        (seven_bound, ".0182", ".018", ".034", ".094", ".007", ".0072"),
        (nine_bound, ".015", ".014", ".030", ".061", ".0049", ".0049"),
        (eleven_bound, ".01071", ".0108", ".023", ".0432", ".0032", ".0036"),
    ]
    for M, *params in rows:
        sig, disk, R0, g, old, inner = map(Q, params)
        l = M.ell
        B = M.b
        cb = (4 * B + 5) / ((2 + B) * (1 + 2 * B))
        wt = Q("2.38") if l == 10 else Q("2.5")
        assert Q("2.375") < cb < wt
        assert 1 - WIDTH / (3 * cb * a) > Q(".53")
        assert 3 * cb * Q(".53") * a > WIDTH
        assert (1 + 2 * B * a) / (1 - B**2 * WIDTH) < Q("1.01")
        assert (1 + B * a) / (3 - B**2 * WIDTH) < Q(".34")
        assert (1 + B * a) / (1 - B**2 * WIDTH / 3) < Q("1.001")
        assert Q(".34") * WIDTH < cb * a
        assert Q("1.01") * WIDTH < 3 * cb * a
        assert 2 * M.be * WIDTH < 5 * a
        for sq, cap in [(15, 4), (75, Q("8.8")), (Q("52.5"), Q("7.3"))]:
            assert root(sq) + B * WIDTH / low(Q(".53") * a) < cap
        M.initial()
        if l == 14:
            floor = Q(".043837")
            args = (*basis.bounds()[l], *M.weighted_legendre())
            assert (1 - B) * (
                Q(".63") * M.smax**2 - a - Q("1.73") * B * Q("2.36") * M.smax
            ) > 1 - M.h0
        else:
            floor = Q(M.ROW[1])
            bound = M.legendre()
            args = (*M.jacobi(), bound)
            s = Q("1.02" if l == 10 else "1.012")
            assert 1 / (1 - B) + a < s**2
            q = M.green(s)[1]
            dp = M.jensen(q, *bound)
            assert q < 2 and 2 * dp * M.smax > M.hl * M.f
            assert (1 - B) * (dp * M.smax**2 - a - M.hl * M.f * M.smax) > 1 - M.h0
        assert seed(l - 3) * (1 - B**2 * WIDTH) > floor
        assert root(a) < Q(".002")
        q = (1 - B) * (Q(".002") + root(10 * (Q(1, 12) + Q(".4") * B * Q(".002"))))
        assert q < 1 and wt * (1 + Q(".002")) / (1 - Q(".002")) < Q("1.6") ** 2
        edges = (
            [low(a)]
            + [Q(i, 1000) for i in range(2, 51)]
            + [Q(i, 100) for i in range(6, int(100 * M.smax) + 1)]
        )
        assert edges[0] > 0 and edges[-1] == M.smax
        ss, rr = root(a), Q("1.6") * root(a)
        for y, z in zip(edges, edges[1:]):
            assert y < z
            _, result = M.slab(y, z, *args, shift=a)
            if result:
                ss = max(ss, result[0])
                rr = max(rr, result[1])
        assert ss < sig and rr < disk
        assert WIDTH + g**2 / 46 < 4 * inner**2
        assert old <= inner < disk < R0
        hess = chart(l)[2] * ((R0 - old) / (R0 - inner)) ** 2
        gradient = 2 * (1 - B) / root(3) - hess * inner
        assert gradient > Q(".95") and (g + 35 * inner) * hess < 8 * gradient
        print(
            "PASS order",
            l - 3,
            "slabs",
            len(edges) - 1,
            "sigma",
            ss,
            "radius",
            rr,
            "slope disk",
            inner,
            flush=True,
        )


def spectral_all():
    common()
    B = Q(".0124")
    assert 1 - WIDTH / (3 * Q("2.4") * SHIFT) > Q(".51")
    assert Q("7.5") * Q(".51") * SHIFT > WIDTH
    assert (1 + 2 * B * SHIFT) / (1 - B**2 * WIDTH) < Q("1.01")
    assert (1 + B * SHIFT) / (3 - B**2 * WIDTH) < Q(".34")
    assert (1 + B * SHIFT) / (1 - B * B * WIDTH / 3) < Q("1.001")
    assert Q(".34") * WIDTH < Q("2.4") * SHIFT
    assert Q("1.01") * WIDTH < Q("7.2") * SHIFT
    assert 2 * Q(".685") * WIDTH < 5 * SHIFT
    assert (1 - B) * (
        Q(".67") * Q(".54") ** 2 - SHIFT - Q("1.73") * Q(".0141") * Q("2.38") * Q(".54")
    ) > Q(".15")
    for sq, cap in [(15, 4), (75, Q("8.8")), (Q("52.5"), Q("7.3"))]:
        assert root(sq) + B * WIDTH / low(Q(".51") * SHIFT) < cap
    table = basis.bounds()
    radii = {}
    sigma = 0
    total = 0
    for l in range(16, 200):
        n = l - 3
        floor = Q(
            ".0438633"
            if l < 21
            else ".04388705"
            if l < 29
            else ".04389325"
            if l < 39
            else ".04389495"
        )
        gb = b(n)
        assert seed(n) * (1 - gb**2 * WIDTH) > floor
        assert (
            gb < B
            and gb * l * l > 3
            and Q(".05127") < Q("1.08") * 2 * ((1 - gb) / 3) ** 3 * (1 - (1 - gb) / 3)
        )
        edges = [low(SHIFT)] + [Q(i, 100) for i in range(1, 55)]
        if l == 16:
            edges.insert(1, Q(".006"))
        cap = Q("1.6") * root(SHIFT)
        for y, z in zip(edges, edges[1:]):
            _, result = spectral(l, y, z, *table[l], shift=SHIFT)
            total += 1
            if result:
                sg, rad, _ = result
                cap = max(cap, rad)
                sigma = max(sigma, sg)
        assert cap < Q(".006")
        radii[l] = cap
    assert sigma < Q(".0058")
    print(
        "PASS",
        total,
        "spectral slabs, sigma bound",
        sigma,
        "radius bound",
        max(radii.values()),
        flush=True,
    )
    return radii


def check(args):
    l, outer = args
    assert chart(l)[0] < 100
    d = 8 if l == 16 else 6 if l < 24 else 5 if l < 40 else 4
    inner = Q(".0028" if l == 16 else ".0022" if l < 24 else ".0019")
    data = pencil(l, d)
    u, v = upper_sqrt(3), upper_sqrt(2 * l + 1)
    assert data[0][1] == 0
    grad = abs(data[0][0]) * v
    ss = -3 * data[1][2]
    zz = -(2 * l + 1) * data[1][0]
    mix = abs(data[1][1]) * u * v
    assert ss - mix / 2 > Q("4.6") and zz - mix / 2 > Q("16.2")
    assert max(ss, zz) + mix / 2 < Q("16.3")
    mags = [
        sum(abs(a) * u**i * v ** (k - i) for i, a in enumerate(row))
        for k, row in enumerate(data, 1)
    ]

    def error(r):
        t = r / R
        return sum(mags[i - 1] * r ** (i - 2) for i in range(3, d + 1)) + 100 * t ** (
            d - 1
        ) / (1 - t)

    for i in range(3):
        e = error(outer)
        if (Q("4.6") - e) * inner**2 > WIDTH + grad**2 / (4 * Q("11.6")):
            break
        assert e < Q("4.6"), (l, float(outer), float(e))
        outer = root((WIDTH + grad**2 / (4 * Q("11.6"))) / (Q("4.6") - e))
    assert (Q("4.6") - error(outer)) * inner**2 > WIDTH + grad**2 / (4 * Q("11.6")), (
        l,
        float(outer),
    )
    t = inner / R
    tail = (
        100
        * t ** (d - 1)
        * (
            d * (d + 1) / (1 - t)
            + 2 * (d + 1) * t / (1 - t) ** 2
            + 2 * t**2 / (1 - t) ** 3
        )
    )
    drift = tail + sum(
        i * (i - 1) * mags[i - 1] * inner ** (i - 2) for i in range(3, d + 1)
    )
    assert drift < Q("2.35"), (l, float(drift))
    assert (Q("9.2") - drift) > 20 * (grad + (Q("32.6") + drift) * inner), (
        l,
        float(drift),
    )
    return l, d, drift


if __name__ == "__main__":
    smaller_orders()
    caps = spectral_all()
    with ProcessPoolExecutor(4) as pool:
        results = list(pool.map(check, caps.items()))
    print(
        "PASS jets and slope checks",
        len(results),
        "drift",
        up(max(y[2] for y in results)),
    )
