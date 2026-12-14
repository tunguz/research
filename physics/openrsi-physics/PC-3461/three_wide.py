"""Order three at logarithmic width .0022 b². See THREE_WIDE.md."""

from math import isqrt, factorial
import sympy as sy

from all_attachment import k as multiplier, norm, sqrt, bounds
from angular_orders import seed
from even_disk_jets import line, ZERO, ONE, P, frac
from three_bound import b, m, beta, cb, E, N, L, y, kernel
from odd_extend_bounds import Q, root, up, low

if not __debug__:
    raise RuntimeError("Enable assertions.")

r = Q(".0022")
shift = Q(".32") * r
eps = r * b * b
offset = r * (Q(".32") + 84 * Q("1.01") ** 2 / (36 * E))
radius_chart = Q(".115")
inner = Q(".04")
outer = Q(".055")


def polynomial(a, B):
    Y = sy.Symbol("Y")
    p = sy.Poly(B * (Y**2 - a) ** 2 - 3 * a * a * (Y - 1) ** 2 * (Y - B), Y)
    assert B > 1 and B**2 > a and p.eval(B) > 0 and p.count_roots(B, sy.oo) == 0


def estimates():
    assert eps < Q(1, 60000)
    assert b == Q(5, 59) and E == 3 * cb
    a = 1 - b * cb
    assert (1 - b) / b * (
        (1 - a) * (Q(32, 3) / Q("3.14") ** 2 - 1) / (1 + low(a)) ** 2 + eps / (1 - a)
    ) < Q(".06")
    assert 1 / (1 - eps / 3) - 1 < eps / 2 and 1 / (1 - eps) - 1 < Q("1.01") * eps
    assert 1 + 4 * m * b * r / beta < Q("1.01")
    assert 120 * Q("1.01") ** 2 * eps < Q(".002")
    alpha = 2 * (1 - m)
    assert 2 * r / E < shift and r * Q("1.01") ** 2 < E * shift
    assert 2 * beta * r < shift * (6 - 4 * m / alpha) and 6 - 4 * m / alpha < Q("5.13")
    assert E * 32 / 11 < Q("4.38") ** 2 and cb / (1 - b) < Q("1.6") ** 2
    # Angular-dependent box prerequisites of verify_order_higher.identities.
    K = seed(3) * (1 - Q(1, 60000))
    assert K > Q(197641728, 4750104241) > Q(26, 625)
    v = Q("5.1") * b
    rho = Q("1.2") * b
    assert K > Q(32, 729) * (1 - rho**2) ** 3
    R0 = m**3 * alpha * sum(v**i / factorial(i) for i in range(7))
    assert R0 > Q(4, 81) * (1 + rho) ** 2
    x = sy.Symbol("x")
    p = sy.Poly(6 * x**4 - 4 * x**3 + R0 + K * x**6 / R0**2, x)
    assert p.eval(0) > 0 and p.count_roots(0, 1) == 0
    assert v < 1 and 1 + v + v * v / (2 * (1 - v / 3)) < Q("1.55")
    polynomial(Q("1.55"), Q("1.28"))
    assert offset < Q(".04") ** 2

    def solve(c):
        return up((c + root(c * c + 4 * offset)) / 2)

    z = solve(L * root(13 * cb / (1 - b)))
    for _ in range(10):
        q = kernel(z)
        assert q * z < 1
        t = (1 + q * z) / max(Q(".70"), 1 - q * z)
        z = solve(L * root(cb * (t + 13 * Q("1.6") * b * z)))
    assert z < Q(".205")
    print("PASS shifted Jacobi comparison, Cauchy upper bound", z)
    for _ in range(10):
        q = kernel(z)
        h = 1 - q * z
        assert h > 0 and 42 > 2 / h
        M = up((1 + q * z) / h)
        aa = up(root((1 - b) ** 2 * Q("1.28") * cb + q * q + 2 * q * z) / h)
        g = up(root(Q(2, 3) * M**3) * aa)
        u = up((Q("5.13") * root(13) / h + Q("4.38") * g * root(42 * M)) / (42 - 2 / h))
        w = y - Q(".4") * u
        assert w > 0
        c = up(E / (15 * w))
        clip = 3 * b * c * root(13)
        assert clip < 1 and 30 * c * w > E
        cost = 15 * c * c * M * (1 + clip / (3 * (1 - clip)))
        z = up(
            root(
                (cost + 30 * c * offset * 36 * E * b * root(13) / N) / (30 * c * w - E)
            )
        )
    assert z < Q(".105")
    z = Q(".105")
    U = 3 * b * z * z + root(3) * Q("4.38") * b * z
    assert U < 1 and (1 - U / 128) ** (-128) < Q("1.09")
    polynomial(Q("1.09"), Q("1.05"))
    assert Q("1.05") * cb < Q("1.52") ** 2
    assert root(3) * cb * b < Q(".33") and root(13) * cb * b < Q(".68")
    assert root(13) * Q("5.13") < Q("18.6") and E < Q("6.57")
    assert (1 - b) * (42 + 2 * root(42)) / low(3) < 30
    assert 42 * (1 - b) < 39 and b < Q(".085")
    assert root(3) < Q("1.74") and root(13) < Q("3.61")
    assert (
        6 * bounds(6)[1] == Q("3.24")
        and 6 * bounds(6)[3] == Q("4.02")
        and bounds(6)[5] == Q(".86")
    )
    print("PASS dual tests, sigma < .105 and volume norm < 1.52 sigma")


# Directed integer grid of THREE_VOLUME §§4–5, with the tighter bounds above.
S = 10**12


def d(s):
    a = Q(s) * S
    assert a.denominator == 1
    return a.numerator


def mul(a, b):
    return (a * b + S - 1) // S


def div(a, b):
    assert b > 0
    return (a * S + b - 1) // b


def radius(*args):
    return 1 + isqrt(sum(x * x for x in args))


def exclude(box):
    (t0, t), (x0, x), (z0, z) = box
    cap = mul(152 * S // 100, t)
    slack = cap * cap - x0 * x0 - z0 * z0
    if slack < 0:
        return 0
    if cap <= d(outer):
        return 1
    h = mul(t, t)
    c = isqrt(slack) + 1
    v = mul(324 * S // 100, cap) + mul(350 * S // 100, h)
    assert v < S
    v = div(v, isqrt(S * S - v * v))
    w = radius(mul(1246 * S // 1000, x), mul(161 * S // 1000, z))
    p = radius(mul(936 * S // 1000, x), mul(566 * S // 1000, z))
    for _ in range(16):
        m = min(cap, radius(x, z, c))
        alpha = min(
            mul(114 * S // 100, x) + mul(64 * S // 100, z) + mul(324 * S // 100, c),
            mul(324 * S // 100, m),
        ) + mul(350 * S // 100, h)
        beta = min(
            mul(155 * S // 100, x) + mul(56 * S // 100, z) + mul(402 * S // 100, c),
            mul(402 * S // 100, m),
        ) + mul(350 * S // 100, h)
        dw = mul(105 * S // 100, c) + mul(alpha, v)
        v = min(v, w + dw)
        u = mul(217 * S // 1000, mul(min(cap, radius(m, h)), radius(S, v)))
        dc = div(mul(z, mul(11 * S // 10, c) + mul(beta, v) + mul(u, p)), S - u)
        c = min(c, mul(z, p) + dc)
    if m <= d(outer):
        return 1
    dw2 = (
        mul(105 * S // 100, dc)
        + mul(alpha, dw)
        + mul(mul(324 * S // 100, c) + mul(35 * S // 10, h), w)
    )
    dc2 = div(
        mul(
            z,
            mul(11 * S // 10, dc)
            + mul(beta, dw)
            + mul(mul(402 * S // 100, c) + mul(35 * S // 10, h), w)
            + mul(u, p + mul(11 * S // 10, c) + mul(beta, v)),
        ),
        S - u,
    )
    err = (
        mul(381 * S // 1000, dc2)
        + mul(mul(392 * S // 1000, x) + mul(70 * S // 1000, z), dw2)
        + mul(86 * S // 100, mul(dc, v) + mul(mul(p, z), dw))
        + mul(67 * S // 1000, mul(z, mul(x, x) + mul(z, z)))
    )
    if 1000 * t0 * t0 + 104 * x0 * x0 + 204 * z0 * z0 > 1000 * S * (
        d(shift) + mul(4627 * S // 100000, z) + err
    ):
        return 2
    # Volume entropy in modes 1 and 6.
    U = (
        mul(186 * S // 10, h)
        + mul(mul(438 * S // 100, t), mul(39 * S, h) + 30 * m)
        + 39
    ) // 40
    a = max(0, x0 - mul(33 * S // 100, h))
    b = max(0, z0 - mul(68 * S // 100, h) - mul(4 * S // 10, U))
    clip = mul(85 * S // 1000, mul(174 * S // 100, a) + mul(1083 * S // 100, b))
    assert clip < S
    if 3 * a * a + 15 * b * b > mul(657 * S // 100, h) * (
        S + div(clip, 3 * (S - clip))
    ):
        return 3
    return None


def volume():
    todo = [((0, d(".105")), (0, d(".16")), (0, d(".16")))]
    count = [0] * 4
    while todo:
        box = todo.pop()
        decision = exclude(box)
        if decision is not None:
            count[decision] += 1
            continue
        k = max(range(3), key=lambda i: box[i][1] - box[i][0])
        lo, hi = box[k]
        mid = (lo + hi) // 2
        assert hi - lo >= 1000000, box
        todo.extend(box[:k] + (part,) + box[k + 1 :] for part in ((lo, mid), (mid, hi)))
    print("PASS norm, capture, compatibility and entropy leaves", count)
    assert Q("1.52") * Q(".105") < Q(".16")
    print("PASS centered norm at most .055", flush=True)


def chart():
    R = radius_chart
    V, X, H, DEN = map(Q, (".385", ".045", ".056", ".966"))
    N = norm(R, X)
    assert H > Q(".04627") * R + Q(".381") * X + (Q(".4") * R + Q(".86") * X) * V
    assert norm(Q(".392"), Q(".070")) < Q(".4")
    assert DEN < 1 - b * (H + root(Q("6.5")) * N * norm(1, V))
    assert (
        R * norm(Q("1.246") + Q("1.14") * V, Q(".161") + Q(".64") * V)
        + (Q("1.05") + Q("3.24") * V) * X
        + Q("3.5") * H * V
        < V
    )
    for i in range(300):
        z = R * Q(i + 1, 300)
        x = R * root(1 - Q(i, 300) ** 2)
        assert (
            z
            * (
                x * (Q(".936") + Q("1.55") * V)
                + z * (Q(".566") + Q(".56") * V)
                + (Q("1.1") + Q("4.02") * V) * X
                + Q("3.5") * H * V
            )
            < DEN * X
        )
    # Every captured real candidate is in this product of balls.
    a = Q("3.24") * outer + Q("3.5") * Q(".105") ** 2
    assert a / low(1 - a * a) < V
    assert (
        outer * (Q("4.02") * outer * norm(1, V) + Q("3.5") * Q(".105") ** 2 * V)
        < DEN * X
    )
    assert b * root(Q("6.5")) < Q(".217")
    gb, gm, gq = b, m, 1 - b
    j = 6
    radius = R
    P = gq * (H + N / low(3))
    assert P < 1 and 2 * P / (1 - P) < 1
    # M is a proposed upper bound on ||E||_infty, via the first jet.
    M = Q(".48") / gb
    d3 = multiplier(j) * radius * (1 + gb * M) * norm(1, V) / DEN
    assert H + sqrt(8) * N + d3 / low(80) < M
    gp = gm * (1 + gb * M)
    inv = 1 / (gm * (1 - gb * M))
    d1 = sqrt(6 * N**2 + d3 * d3 / 60)
    d2 = sqrt(24 * N**2 + d3 * d3 / 6)
    u, v, t = [
        3 * gm * gb * val / low(Q(".75") ** i) for i, val in enumerate((d1, d2, d3), 1)
    ]
    a = gb * (1 + P)
    y = gb * (1 + 4 * gq * norm(H, N))
    h = 2 * gb * (1 + gq * M)
    p = y * u + a * v + a * u * u * inv + 2 * gp * (1 + gp)
    dp = (
        h * u
        + 2 * y * v
        + a * t
        + y * u * u * inv
        + 2 * a * u * v * inv
        + a * u**3 * inv**2
        + 2 * u * (1 + 2 * gp)
    )
    U = u * inv
    cap = (
        gp
        * (
            y * (2 * U * p * p + p * dp)
            + a * (U * U * p * p + U * p * dp + dp * dp)
            + (4 + 6 * gp) * p * p
        )
        + p**3
    )
    assert (cap / seed(3) + 1) / gb**2 < 10**8
    print(
        "PASS order-three warp chart at .115, real capture and complex bounds",
        flush=True,
    )


def jets():
    vals = [line(3, t, 36) for t in range(37)]
    for f in range(2):
        for k in range(1, 37):
            out = ZERO
            bas = ONE
            for i in range(k + 1):
                out += (vals[i][f][k] - out(i)) * bas / bas(i)
                bas *= P([-i, 1])
            assert all(out(i) == v[f][k] for i, v in enumerate(vals))
            assert all(not out[i] for i in range(k + 1) if i % 2 != f)
            yield f, k, [frac(out[i]) for i in range(k + 1)]


def geometry(rows):
    norms = [{}, {}]
    for f, i, row in rows:
        if i == 1 and f == 0:
            assert row[1] == 0 and 0 < row[0] * root(13) < Q(".304")
        if i == 2 and f == 0:
            t, z = -3 * row[2], -13 * row[0]
            assert row[1] == 0 and t > Q("4.26") and z - t > 12 and z < 17
        if i == 1 and f == 1:
            assert (
                row[0] == 0
                and row[1] == -2 * (1 - b) / 3
                and abs(row[1]) * low(3) > Q("1.05")
            )
        norms[f][i] = sum(
            abs(a) * root(3) ** k * root(13) ** (i - k) for k, a in enumerate(row)
        )
    major = [10**8 + 1, 2]
    for f, a in enumerate(norms):
        assert set(a) == set(range(1, 37))
        assert sum(v * radius_chart**i for i, v in a.items()) < 1
        e = Q(".002")
        drift = 2 * major[f] * ((inner + e) / radius_chart) ** 37 / e**2
        drift += sum(i * (i - 1) * v * inner ** (i - 2) for i, v in a.items() if i >= 3)
        if f == 0:
            assert drift < 1
            for t in (inner, outer):
                error = major[0] * (t / radius_chart) ** 37 + sum(
                    v * t**i for i, v in a.items() if i >= 3
                )
                assert Q(".304") ** 2 / 48 - Q("4.26") * t * t + error < -r
        else:
            assert drift + 2 * a[2] < Q(".2")
    assert Q("1.05") - Q(".2") * inner > 1
    assert 7 / (Q(".304") + 35 * inner) > Q(".2")
    print(
        "PASS 37 exact rays, both axes, annulus .04 through .055, curvature and slope winding"
    )
    print("PASS order-three angular and slope counts for log(K/K3) >=", -eps)


if __name__ == "__main__":
    estimates()
    volume()
    chart()
    geometry(jets())
