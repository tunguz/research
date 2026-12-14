"""Volume-coordinate operator bounds and low-degree terms for THREE_VOLUME.md.

Generate the matrix entries as rational polynomial integrals multiplied by
square roots of rationals. Only Arb ball operations are used after scaling.
"""

from functools import lru_cache
from flint import arb as B, fmpq as Q, fmpq_poly as P, arb_mat, ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")
ctx.prec = 144
b = Q(5, 59)
q = 1 - b
A = P([1, 0, -1])
X = P([0, 1])
N = 36


def lam(i):
    return i * (i + 1)


def sq(i):
    l = lam(i)
    return l * (l - 2) * (l - 6)


@lru_cache(None)
def raw(j):
    p = P.legendre_p(j)
    d2 = p.derivative().derivative()
    if j == 0:
        nu = P([-q])
    elif j == 1:
        nu = -q * X / 3
    else:
        nu = 2 * q * A * d2 / (lam(j) * (lam(j) - 2))
    assert (A * nu).derivative().derivative() == 2 * q * p
    return p, d2, d2.derivative(), nu, nu.derivative()


@lru_cache(None)
def scale(i):
    return B(Q(2 * i + 1, sq(i))).sqrt()


def mean(p):
    a = p.integral()
    return (a(1) - a(-1)) / 2


# F, T and H (last only on row 6). Index 2 has no W channel.
@lru_cache(None)
def entry(i, j, k):
    if k < 3 or i < 2 or (i + j + k) % 2 or j > i + k or k > i + j or i > j + k:
        return (B(0),) * 3
    e, _, _, v, dv = raw(j)
    _, a, s, _, _ = raw(i)
    w = A**3 * raw(k)[2]
    factor = B(2 * j + 1).sqrt() * scale(k)
    if i == 2:
        t = -2 * factor * B(5 * sq(6)).sqrt() * mean(a * dv * w) / (36 * 24)
        return B(0), t, B(0)
    m = mean(((lam(i) - 6) * (v * s - 2 * dv * a) - 36 * b * e * s) * w)
    factor *= scale(i)
    if i == 6:
        return B(0), B(0), -factor * m / 36
    f = factor * m / (42 - lam(i))
    t = B(Q(sq(6), sq(i))).sqrt() * (f + b * factor * mean(e * s * w))
    return f, t, B(0)


def norm2(a):
    return sum(x * x for x in a)


def low_terms():
    assert entry(6, 0, 6)[2].contains(1)
    assert -B(".04627") < entry(6, 6, 6)[2] < 0
    for j, fw, tw, hw in ((1, "1.246", ".936", ".392"), (6, ".161", ".566", ".070")):
        for index, bound in enumerate((fw, tw)):
            assert norm2(entry(i, j, 6)[index] for i in range(2, 13)) < B(bound) ** 2
        assert norm2(entry(6, j, k)[2] for k in range(3, 13) if k != 6) < B(hw) ** 2
    assert norm2(entry(6, j, 6)[2] for j in range(2, 13) if j != 6) < B(".381") ** 2

    # Homogeneous quadratic and cubic terms on E1=x and E6=z.
    def leading(x, z):
        e = {1: B(x), 6: B(z)}

        def act(a, w, r):
            return {
                i: sum(
                    entry(i, j, k)[r] * u * v
                    for j, u in a.items()
                    for k, v in w.items()
                )
                for i in range(2, 13)
            }

        def scalar(a, w):
            return sum(
                entry(6, j, k)[2] * u * v for j, u in a.items() for k, v in w.items()
            )

        p = {6: B(1)}
        v = act(e, p, 0)
        c = {i: z * g for i, g in act(e, p, 1).items()}
        v2 = act(c, p, 0)
        c2 = act(c, p, 1)
        for i, t in act(e, v, 0).items():
            v2[i] += t
        for i, t in act(e, v, 1).items():
            c2[i] = z * (c2[i] + t)
        return scalar(c, p) + scalar(e, v), scalar(c2, p) + scalar(e, v2) + scalar(c, v)

    q1, _ = leading(1, 0)
    q2, c2 = leading(0, 1)
    _, c3 = leading(1, 1)
    assert q1 > B(".104") and q2 > B(".204")
    assert abs(c2) < B(".067") and abs(c3 - c2) < B(".067")
    print(
        "PASS leading matrix entries and quadratic and cubic coefficients",
        q1.str(9),
        q2.str(9),
        c2.str(9),
        (c3 - c2).str(9),
    )


def uniform():
    # Squared multiplier sums for the E times W terms up to 300,
    # i >= 301 uses gap >= i²/2, sq(i)>=i⁶/2, (2i+1)/2<=1.01i.
    for t in [False, True]:
        c1, c2, c3 = ("1.84", "1.59", "1.05") if t else ("1.89", "1.07", "1.03")
        c1, c2, c3 = map(B, (c1, c2, c3))
        total = Q(0)
        for i in range(3, 301):
            if i == 6:
                continue
            d = lam(i) - 6
            gap = abs(42 - lam(i))
            factor = Q(sq(6), sq(i)) if t else Q(1)
            assert factor * (d * q / gap) ** 2 / 3 < c1 * c1
            assert factor * 16 * d * q * q / (3 * gap**2) < c2 * c2
            total += factor * Q(2 * i + 1, 2) * (b * (d if t else 36) / gap) ** 2
            assert factor * ((d * q + b * (d if t else 36)) / gap) ** 2 < B("3.5") ** 2
        tail = (
            2 * sq(6) * Q(101, 100) * 4 * b * b / (4 * 300**4)
            if t
            else Q(101, 100) * (72 * b) ** 2 / (2 * 300**2)
        )
        assert total + tail < c3 * c3
        if t:
            assert (c1 + c2 + c3) ** 2 + Q(sq(6), 24) * 16 * q * q / (3 * 36**2) < B(
                "5.4"
            ) ** 2
        else:
            assert c1 + c2 + c3 < B("4.1")
    assert q / B(3).sqrt() + 2 * q / (3 * B(3).sqrt()) + b * B("6.5").sqrt() < B("1.1")
    assert b * B("6.5").sqrt() < B(".217")
    print("PASS full complementary and resonant bounds")


def columns():
    # Tail i>N uses the largest coefficient at the first possible degree.
    d = lam(N + 1) - 6
    gap = d - 36
    for r, u, v in [(0, "1.05", "1.10"), (1, "1.10", "1.2")]:
        # Input W=p, varying E orthogonal to 0,1,6.
        hs = norm2(
            entry(i, j, 6)[r]
            for i in range(2, N + 1)
            for j in range(2, i + 7)
            if j != 6
        )
        l = lam(N + 1 - 6)
        tail = B("6.5").sqrt() * (
            Q(d, gap) * 2 * q / B(l * (l - 2)).sqrt()
            + 4 * q * B(d).sqrt() / (B(3).sqrt() * gap)
            + b * (d if r else 36) / gap
        )
        if r:
            tail *= B(Q(sq(6), sq(N + 1))).sqrt()
        assert hs + tail * tail < B(u) ** 2, (hs, tail, u)
        print("PASS varying E, operator", r, "squared bound", (hs + tail * tail).str(6))
        for j, goal in (
            (1, "1.14" if not r else "1.55"),
            (6, ".64" if not r else ".56"),
        ):
            rows = [
                [entry(i, j, k)[r] for k in range(3, N + j + 1) if k != 6]
                for i in range(2, N + 1)
            ]
            a = arb_mat(rows)
            g = a * a.transpose()
            for _ in range(6):
                g = g * g
            trace = sum(g[i, i] for i in range(g.nrows()))
            v = (
                q / B(3).sqrt()
                if j == 1
                else 2 * q * B("6.5").sqrt() / B(42 * 40).sqrt()
            )
            tail = (
                Q(d, gap) * v
                + 4 * q * B(d).sqrt() / (B(3).sqrt() * gap)
                + b * (d if r else 36) * B(2 * j + 1).sqrt() / gap
            )
            if r:
                tail *= B(Q(sq(6), sq(N + 1))).sqrt()
            assert (
                tail * tail < B(goal) ** 2
                and trace < (B(goal) ** 2 - tail * tail) ** 64
            ), (r, j, goal, tail, trace)
            print("PASS varying W, operator", r, "E degree", j, "bound", goal)


if __name__ == "__main__":
    low_terms()
    uniform()
    columns()
