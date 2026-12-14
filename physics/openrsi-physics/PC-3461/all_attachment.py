"""Exact margins for ALL_ATTACHMENT.md. No interval or floating-point routines."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions.")


def up(x):
    x = Q(x)
    return Q((x.numerator * 10**12) // x.denominator + 1, 10**12)


def sqrt(x):
    x = Q(x)
    assert x >= 0
    return Q(isqrt(x.numerator * 10**24 // x.denominator) + 1, 10**12)


def low(x):
    return sqrt(x) - Q(1, 10**12)


def norm(x, y):
    return sqrt(x * x + y * y)


def lam(i):
    return i * (i + 1)


def c(i):
    return lam(i) - 6


def b(i):
    return Q(10, 3 * lam(i) - 8)


def k(i):
    return sqrt(lam(i) * (lam(i) - 2) * c(i))


# First index, r, f, g, t, u, d, e, h_0, V, B.
rows = {
    5: ".44 .58 .59 .70 .57 .95 .34 2.18 .477 .252",
    6: ".48 .54 .59 .67 .58 .86 .26 1.90 .495 .288",
    7: ".52 .50 .59 .64 .59 .80 .20 1.72 .517 .330",
    8: ".54 .47 .58 .62 .58 .76 .17 1.57 .471 .319",
    10: ".60 .43 .57 .59 .58 .71 .12 1.39 .525 .402",
    20: ".72 .35 .55 .52 .55 .62 .05 1.01 .528 .506",
    50: ".72 .32 .53 .62 .53 .59 .011 .80 .471 .558",
}


def bounds(L):
    return tuple(map(Q, rows[L].split()))


def linear(m, q):
    return q * ((m + 6 * sqrt(m)) / low(3) + Q(28, 3) * sqrt(Q(m + 12, 3)))


def operators(j, f, g, t, u):
    q = 1 - b(j)
    j3 = k(j)
    # For i>=151 gap>.89 i², k_i>i³, b_j k_j <4j.
    assert 4 <= j <= 49 and b(j) * j3 < 4 * j
    assert Q(11, 100) * 151**2 > lam(j)
    assert Q(4 * j, 151) < Q(10, 3)
    assert Q(10, 3) ** 2 * Q(101, 100) / Q(".89") ** 2 < 15
    assert Q(15, 2 * 150**2) < Q(".0005")
    # Above 150, sqrt(c_i(c_i+16)) <= i(i+1)+10 < 1.01 i².
    assert Q(151 + 10, 151**2) < Q(".01")
    # gamma <= 1, q*c_i+b*c_j<c_i for i>150.
    df = dt = Q("1.14")
    assert df > Q("1.01") / Q(".89")
    dt = max(dt, 4 * j3 / c(j) / low(24))
    cf = ct = df
    rf = rt = Q(".0005")
    for i in range(3, 151):
        if i == j:
            continue
        gap = abs(lam(j) - lam(i))
        gamma = j3 / low(lam(i) * (lam(i) - 2) * c(i))
        a = sqrt(c(i) * (c(i) + 16)) / gap
        df = max(df, a)
        dt = max(dt, gamma * a)
        cf = max(cf, (q * c(i) + b(j) * c(j)) / gap)
        ct = max(ct, gamma * c(i) / gap)
        rf += (b(j) * c(j) / gap) ** 2 * (i + Q(1, 2))
        rt += (b(j) * gamma * c(i) / gap) ** 2 * (i + Q(1, 2))
    assert q * df / low(3) + sqrt(rf) < f and cf < g
    assert q * dt / low(3) + sqrt(rt) < t and ct < u


def finite(L, j):
    r, f, g, t, u, d, e, h0, _, _ = bounds(L)
    q = 1 - b(j)
    mu = lam(j) - 12
    a = r / j
    # Mean bound with a trial vanishing outside |arcsin x| < 4/5.
    phi = Q(4, 5)
    cos = Q(".696")
    assert 1 - phi**2 / 2 + phi**4 / 24 - phi**6 / 720 > cos
    trial = (Q(11, 7) * (j - 2) / phi) ** 2 + Q(35, 4) / cos**2 - Q(49, 4)
    cost = 9 * q * (sqrt(8) + 1 / low(3)) * sqrt(2 * (j - 2) / (phi * cos**5))
    floor = (
        1
        - (trial - mu + a * (linear(trial, q) + cost)) / (trial + Q(28, 3))
        - q * a / low(3)
    )
    assert floor > Q(".04") and linear(mu, q) * a < mu
    assert linear(mu, q) + 3 * q * q * a / floor < c(j) * h0

    operators(j, f * j, g * j, t * j, u * j)
    p = sqrt(j + Q(1, 2))
    d0 = q * sqrt(Q(1, 3) * (1 + Q(16, c(j))))
    assert d0 + b(j) * p < d and b(j) * (d0 + q * p) < e


def tail():
    L = 50
    r, f, g, t, u, d, e, h0, _, _ = bounds(L)
    a = r / L
    # Central test: trial <= 4 j^2, linear error <= 3 j^2,
    # maximal error <= 125 sqrt(j). Exclude q*h >= .9.
    assert (Q(11, 7) / Q(".8")) ** 2 + Q(35, 4) / Q(".696") ** 2 / L**2 < 4
    assert (4 + 12 * Q(1, L)) / low(3) + Q(28, 3) * sqrt((4 + Q(12, L**2)) / 3) / L < 3
    assert 9 * (sqrt(8) + 1 / low(3)) * sqrt(Q(2) / Q(".8") / Q(".696") ** 5) < 125
    assert Q(".1") * 4 + a * (3 + 125 / (L * low(L))) < 1
    assert 1 - Q(".9") - a / low(3) > Q(".09")
    z = 1 + Q(1, L)
    cost = (z + (6 + Q(28, 3)) * sqrt(z) / L) / low(3)
    assert cost * a < 1 and cost + 3 * a / Q(".09") / L**2 < h0
    # For j >= 50, k(j) <= w j^3, b(j) <= 10/(3 j^2).
    w = (1 + Q(1, 2 * L)) ** 3
    assert Q(10, 3) * w < 4
    s = sqrt(Q(".825") / L)
    assert norm(Q(".5") + Q(1, L), 4 * Q(".55") / L) / low(3) + Q(10, 3) * s / L < f
    assert sqrt(1 + Q(1, L)) / 2 < Q(".55")
    assert Q(".5") + Q(1, L) + Q(10, 3) / L**3 < g
    t0 = max(w / low(12), w / (2 * low(1 - Q(1, L))))
    td = max(2 * w / low(120), w / (L * (1 - Q(2, L)) ** 2))
    assert (
        t0 < u
        and max(norm(t0, 2 * td), 4 * w / low(24)) / low(3) + Q(10, 3) * w * s / low(12)
        < t
    )
    d0 = sqrt((1 + Q(16, L**2)) / 3)
    assert d0 + Q(10, 3) * sqrt(L + Q(1, 2)) / L**2 < d
    assert Q(10, 3) * (d0 + sqrt(L + Q(1, 2))) / L**2 < e


def chart(L):
    r, f, g, t, u, d, e, h0, V, B = bounds(L)
    R = r + Q(".001")
    N = norm(R, B)
    A = N * norm(1, V)
    H = d * A
    den = 1 - e * A / L
    assert den > 0 and (H + N / low(3)) / L < 1
    assert f * A + g * H * V < V
    assert R * (t * A + u * H * V) < den * B
    assert b(L) * (H + sqrt(8) * N) / L + 2 * 4 * R * norm(1, V) / (low(80) * den) < 1
    # Capture from a centered norm <= r/j.
    H = h0 * r
    assert f * r + g * H < 1
    v = up(f * r / low((1 - g * H) ** 2 - (f * r) ** 2))
    for _ in range(5):
        H = min(H, d * r * norm(1, v))
        v = min(v, up(f * r / low((1 - g * H) ** 2 - (f * r) ** 2)))
    A = r * norm(1, v)
    H = min(H, d * A)
    assert e * A < L and v < V
    assert r * (t * A + u * H * v) < B * (1 - e * A / L)
    print("PASS attachment at centered norm <=", r, "/ ell from ell =", L)


def one():
    r = Q(".185")
    R = r + Q(".000001")
    q = 1 - b(4)
    operators(4, Q("2.46"), Q("2.21"), Q("2.88"), Q("2.3"))
    assert q * 6 + b(4) * 14 < 8 * Q(".943")
    assert b(4) < Q(".193")
    assert linear(8, q) < 14 * Q("2.23") and linear(8, q) * r < 8
    # Two-mode upper bound as in ONE_ATTACHMENT.md section 4.
    a = Q(".467") * r
    assert q / low(3) < Q(".467")
    t = 1 / q
    for i in range(5):
        u = 6 * r - 8 * (1 - q * t)
        w = Q("7.52") * r
        lam = (u + w + norm(u - w, 2 * Q("5.19") * r)) / 2
        if i == 0:
            cost = 9 * (q * sqrt(8) * r + a) * Q("2.46")
        else:
            assert 1 - q * t > a
            cost = 9 * a**2 / (1 - q * t - a)
        t = up((lam + cost) / 14)
    assert t < Q(".12")

    def inverse(h, f):
        margin = 1 - f - max(Q(".943") * h, Q("2.21") * min(Q(".12"), h))
        assert margin > 0
        return margin

    H0 = Q("2.23") * r
    V0 = up(Q("1.08") * r / inverse(H0, Q("2.46") * r))

    def check(s0, s, z0, z):
        if s0 * s0 + z0 * z0 > r * r:
            return True
        # Open coordinate margins for the chart at boundary points.
        s += R - r
        z += R - r

        def data(x, n, v):
            h = (
                Q(".1308") * z
                + Q(".54") * x
                + min(Q("1.4") * n, Q(".34") * s + Q(".18") * z + Q("1.4") * x) * v
            )
            den = 1 - Q(".193") * (h + sqrt(Q("4.5")) * n * norm(1, v))
            assert den > 0
            f0 = min(Q("1.08") * n, norm(Q(".754") * s, Q(".266") * z) + Q(".76") * x)
            f1 = min(Q("2.46") * n, Q(".81") * s + Q(".68") * z + Q("2.46") * x)
            t0 = min(n, norm(Q(".451") * s, Q(".56") * z) + Q(".83") * x)
            t1 = min(Q("2.88") * n, Q(".91") * s + Q(".66") * z + Q("2.88") * x)
            return h, den, f0, f1, z * (t0 + (t1 + Q("2.3") * h) * v) / den

        # Try finite radii, independently of the capture iterations.
        pairs = []
        for B, V in [
            (Q(i, 1000), Q(j, 1000)) for i in range(15, 61, 5) for j in (200, 250)
        ]:
            N = norm(R, B)
            h, den, f0, f1, y = data(B, N, V)
            if f0 + (f1 + Q("2.21") * h) * V >= V or y >= B:
                continue
            assert q * (h + N / low(3)) < 1
            assert (
                b(4) * (h + sqrt(8) * N + 2 * k(4) * R * norm(1, V) / (low(80) * den))
                < 1
            )
            pairs.append((B, V))
        if not pairs:
            return False
        x = sqrt(r * r - s0 * s0 - z0 * z0)
        H, v = H0, V0
        for _ in range(60):
            h, _, f0, f1, step = data(x, r, v)
            H = min(H, h)
            v = min(v, up(f0 / inverse(H, f1)))
            x = min(x, up(step))
            if any(x < B and v < V for B, V in pairs):
                return True
        return False

    boxes = [(Q(0), r, Q(0), r)]
    count = 0
    while boxes:
        s0, s, z0, z = boxes.pop()
        if check(s0, s, z0, z):
            count += 1
            continue
        assert max(s - s0, z - z0) > Q(1, 10000), (s0, s, z0, z)
        if s - s0 >= z - z0:
            a = (s0 + s) / 2
            boxes.extend([(s0, a, z0, z), (a, s, z0, z)])
        else:
            a = (z0 + z) / 2
            boxes.extend([(s0, s, z0, a), (s0, s, a, z)])
    assert 2 * r * b(4) * q / 3 > Q(".01915")
    print("PASS order-one attachment at centered norm <= .185, terminal boxes", count)


if __name__ == "__main__":
    assert Q(22, 7) ** 2 / 12 < Q(".825")
    for L, end in ((5, 6), (6, 7), (7, 8), (8, 10), (10, 20), (20, 50), (50, 50)):
        for j in range(L, end):
            finite(L, j)
        if L == 50:
            tail()
        chart(L)
    one()
