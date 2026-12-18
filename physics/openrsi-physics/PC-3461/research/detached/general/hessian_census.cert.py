"""Arb certificate of a strict maximum at negative order-four sign.

Run directly with python-flint. See hessian_census.md for the proof.
"""

from hessian_nodal import certify

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
from flint import arb as B, arb_mat as Mat, ctx

ctx.prec = 352
SIG = B(2) ** (-17)


def norm(z):
    return (
        abs(z[0]) + SIG * sum(map(abs, z[1:4])) + SIG**2 * sum(map(abs, z[4:]))
    ).abs_upper()


def tail(w, h, state, axis):
    n = len(w) - 1
    Y = [[norm(z) for z in c] for c in zip(*w)]
    R = [sum(v).abs_upper() for v in Y]
    h = h.abs_upper()
    W = [[B(0)] for i in range(7)]
    for j in range(7):
        for z in reversed(Y[j]):
            W[j].append((W[j][-1] + z).abs_upper())

    def high(i, j):
        return sum(z * W[j][k + 1] for k, z in enumerate(Y[i])).abs_upper()

    H = {(2, j): high(2, j) for j in range(7)}
    H[0, 4] = high(0, 4)
    errs = [B(0)] * 7
    for _ in range(35):

        def pp(i, j):
            return H[i, j] + errs[i] * R[j] + errs[j] * (R[i] + errs[i])

        def ln(i):
            return errs[i] + Y[i][-1]

        b = h / (n + 1)
        if axis:
            # C is six times G minus a constant. Bound next C via next G.
            fg = b * ln(1) + 2 * h * pp(2, 0)
            fa = b * ln(3) + 2 * h * pp(2, 1)
            fu = 2 * h * pp(2, 3) + b * pp(0, 4)
            val = [
                fg,
                fa,
                6 * fg,
                fu,
                2 * h * pp(2, 4) + 10 * fu / (n + 4),
                2 * h * pp(2, 5),
                b * ln(5) + 2 * h * pp(2, 6),
            ]
        else:
            val = [
                b * ln(1),
                b * (pp(2, 1) / 2 + ln(3)),
                b * (6 * ln(0) + pp(2, 2) / 2),
                b * (pp(2, 3) + pp(0, 4)),
                b * (10 * ln(3) + 3 * pp(2, 4) / 2),
                b * pp(2, 5) / 2,
                b * ln(5),
            ]
        if all(x < y for x, y in zip(val, errs)):
            break
        errs = [(2 * x + B("1e-106")).abs_upper() for x in val]
    else:
        raise ArithmeticError(errs)
    assert max(errs) < B("1e-65")
    if axis:
        # H=1-2t(6G-2) stays away from zero during the cap step.
        assert 2 * h * (R[2] + errs[2]) < 1
    # Simple cap and interior positivity on [0,1].
    for j in [0, 5]:
        coeff = [t[j][0] for t in w]
        for lo in range(4):
            t = B((lo + 0.5) / 4, 0.125)
            f = coeff[-1]
            for q in reversed(coeff[:-1]):
                f = f * t + q
            assert f > errs[j], (j, lo, f, errs[j])
    return [
        tuple(
            x + B(0, t / (SIG ** (0 if i == 0 else 1 if i < 4 else 2)))
            for i, x in enumerate(z)
        )
        for t, z in zip(errs, state)
    ]


# coefficients of total degree two Taylor jet, 3 independent variables
def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(a, b):
    x, y, z, v, a11, a12, a13, a22, a23, a33 = a
    t, p, q, r, b11, b12, b13, b22, b23, b33 = b
    return (
        x * t,
        x * p + y * t,
        x * q + z * t,
        x * r + v * t,
        x * b11 + y * p + a11 * t,
        x * b12 + y * q + z * p + a12 * t,
        x * b13 + y * r + v * p + a13 * t,
        x * b22 + z * q + a22 * t,
        x * b23 + z * r + v * q + a23 * t,
        x * b33 + v * r + a33 * t,
    )


def c(x):
    return (B(x),) + (B(0),) * 9


def sc(a, b):
    return tuple(x * b for x in a)


def inv(a):
    v = 1 / a[0]
    r = sc(sub(c(a[0]), a), v)
    return sc(add(c(1), add(r, mul(r, r))), v)


def var(x, j):
    a = x.exp()
    return tuple(
        a if k in (0, j) else a / 2 if k == [0, 4, 7, 9][j] else B(0) for k in range(10)
    )


def step(z, h, N, axis=False, r=None):
    w = [z]
    for i in range(N):
        g, a, b, u, v, q, x = w[i]
        if axis:
            jg, ja, jb, ju, jv, jq, jx = a, u, c(0), c(0), c(0), c(0), q
            for j in range(i + 1):
                f = w[i - j][2]
                G, A, _, U, V, Q, X = w[j]
                t = sc(f, 2 * j)
                tt = add(t, f)
                jg = add(jg, mul(t, G))
                ja = add(ja, mul(tt, A))
                ju = add(ju, add(mul(add(tt, f), U), mul(w[i - j][0], V)))
                jv = add(jv, mul(add(tt, sc(f, 2)), V))
                jq = add(jq, mul(tt, Q))
                jx = add(jx, mul(t, X))
            k = h / (i + 1)
            jg = sc(jg, k)
            ja = sc(ja, k)
            ju = sc(ju, k)
            jv = sc(sub(sc(jv, h), sc(ju, 10)), B(1) / (i + 4))
            y = (jg, ja, sc(jg, 6), ju, jv, sc(jq, k), sc(jx, k))
        else:
            ra = rr = ru = gv = rv = rq = c(0)
            for j in range(i + 1):
                R = w[i - j][2]
                G, A, B1, U, V, Q, X = w[j]
                ra = add(ra, mul(R, A))
                rr = add(rr, mul(R, B1))
                ru = add(ru, mul(R, U))
                gv = add(gv, mul(w[i - j][0], V))
                rv = add(rv, mul(R, V))
                rq = add(rq, mul(R, Q))
            k = h / (i + 1)
            y = (
                sc(a, k),
                sc(add(sc(ra, 0.5), u), k),
                sc(sub(sub(sc(g, 6), c(2 if i == 0 else 0)), sc(rr, 0.5)), k),
                sc(sub(ru, gv), k),
                sc(sub(sc(u, 10), sc(rv, 1.5)), k),
                sc(rq, k / 2),
                sc(q, k),
            )
        w.append(y)
    state = [tuple(sum(y) for y in zip(*j)) for j in zip(*w)]
    state = tail(w, h, state, axis)
    if axis:
        g, a, C, u, v, q, x = state
        return (g, sc(a, B(1) / r), c(r), sc(u, h), sc(v, -h / r), sc(q, B(1) / r), x)
    return tuple(state)


def cap(X, r, N):
    g, p, k = [var(y, i + 1) for i, y in enumerate(X)]
    a = sub(p, sc(mul(g, sub(c(1), g)), 2))
    u = sub(sc(mul(k, inv(mul(g, p))), 0.5), sc(mul(sub(c(1), g), sub(p, g)), 2))
    return step(
        (g, a, sub(sc(g, 6), c(2)), u, sc(u, B(-10) / 3), c(1), c(0)),
        B(1) / r**2,
        N,
        True,
        r,
    )


def half(X, r, S, N):
    y = cap(X, r, N)
    h = S / 2
    while h > 0:
        t = B(
            (0.235)
            / (
                1
                + 0.65 * abs(float(y[2][0]))
                + 0.5 * abs(float(y[1][0]))
                + 0.6 * float(y[0][0])
            )
        )
        if float(h) < float(t):
            t = h
            h = B(0)
        else:
            h -= t
        assert t > 0
        y = step(y, t, N)
    assert h.is_zero()
    return y


def mv(vals):
    return Mat([[v] for v in vals])


class J:
    def __init__(self, v, d=None, h=None):
        self.v = B(v)
        self.d = d if d is not None else Mat(6, 1)
        self.h = h if h is not None else Mat(6, 6)

    def __add__(self, r):
        r = r if isinstance(r, J) else J(r)
        return J(self.v + r.v, self.d + r.d, self.h + r.h)

    __radd__ = __add__

    def __neg__(self):
        return J(-self.v, -self.d, -self.h)

    def __sub__(self, r):
        return self + (-r)

    def __rsub__(self, r):
        return r + (-self)

    def __mul__(self, r):
        if not isinstance(r, J):
            return J(self.v * r, self.d * r, self.h * r)
        outer = self.d * r.d.transpose()
        return J(
            self.v * r.v,
            self.d * r.v + r.d * self.v,
            self.h * r.v + r.h * self.v + outer + outer.transpose(),
        )

    __rmul__ = __mul__

    def inv(self):
        v = 1 / self.v
        return J(
            v, -self.d * v * v, (self.d * self.d.transpose() * (2 * v) - self.h) * v * v
        )

    def log(self):
        v = 1 / self.v
        return J(
            self.v.log(), self.d * v, (self.h - self.d * self.d.transpose() * v) * v
        )

    def __truediv__(self, r):
        return self * (r.inv() if isinstance(r, J) else B(1) / r)


def lift(y, js):
    g, a, r, u, v, q, x = y
    rhs = (
        a,
        add(sc(mul(r, a), 0.5), u),
        sub(sub(sc(g, 6), c(2)), sc(mul(r, r), 0.5)),
        sub(mul(r, u), mul(g, v)),
        sub(sc(u, 10), sc(mul(r, v), 1.5)),
        sc(mul(r, q), 0.5),
        q,
    )
    zz = [(t[0], tt[0]) + (B(0),) * 8 for t, tt in zip(y, rhs)]
    g1, a1, r1, u1, v1, q1, x1 = zz
    sec = (
        a1,
        add(sc(mul(r1, a1), 0.5), u1),
        sub(sub(sc(g1, 6), c(2)), sc(mul(r1, r1), 0.5)),
        sub(mul(r1, u1), mul(g1, v1)),
        sub(sc(u1, 10), sc(mul(r1, v1), 1.5)),
        sc(mul(r1, q1), 0.5),
        q1,
    )
    out = []
    for t, tt, ttt in zip(y, rhs, sec):
        b = J(t[0])
        b.d[5, 0] = tt[0] / 2
        b.h[5, 5] = ttt[1] / 4
        k = 4
        for i, I in enumerate(js):
            b.d[I, 0] = t[i + 1]
            b.h[I, 5] = b.h[5, I] = tt[i + 1] / 2
            for J1 in js[i:]:
                b.h[I, J1] = b.h[J1, I] = t[k] * (2 if I == J1 else 1)
                k += 1
        out.append(b)
    return out


def calc(X, N):
    l = lift(half([X[0], X[1], X[4]], 16, X[5], N), [0, 1, 4])
    r = lift(half([X[2], X[3], X[4]], 10, X[5], N), [2, 3, 4])
    e = [l[i] - r[i] * (1 if i in [0, 3] else -1) for i in range(5)]
    h = l[5] / (l[5] + r[5])
    a = 1 - h
    length = a * l[6] + h * r[6]
    m = (2 - length.inv()) / 6
    q = (1 - 2 * h) / (2 * length)
    assert a.v > 0 and h.v > 0 and length.v > 0 and m.v > abs(q.v) and 3 * m.v < 1
    ka = 8 * m * (m * m - q * q) * (1 - 2 * m) * ((1 - m) * (1 - m) - q * q)
    f = (J(X[4], mv([0, 0, 0, 0, 1, 0])) - ka.log() * B(2).sqrt()) * 2 / 3
    E = mv([z.v for z in e[:4]])
    M = Mat([[z.d[i, 0] for i in range(6)] for z in e[:4]])
    # Match the fifth state using the monotonicity of the common integral in v.
    G, A, R, U = (u.v for u in l[:4])
    V = l[4].v.union(-r[4].v)
    P = 2 * G * (1 - G) + R * A + U - A * A / G
    Ps = 2 * G * A + 2 * (R - A / G) * U - G * V - R * A * A / G + A**3 / G**2
    Kv = G * (P * (A - R * G) + 2 * G * Ps)
    assert abs(Kv) > 0
    # Orientation h measures right-slope fraction. Physical lengths scale
    # along with slopes, so compare at unit [-1, 1] interval length 2.
    info = (2 * a.v / length.v, 2 * h.v / length.v, h.v, length.v, Kv, length, h)
    return (E, M, f, e[:4]), info


def kkt(vals, mu):
    E, M, f, e = vals
    H = f.h - sum((z.h * mu[i, 0] for i, z in enumerate(e)), Mat(6, 6))
    d = f.d - M.transpose() * mu
    rhs = mv(d.entries() + E.entries())
    J = Mat(
        [[(H[i, j] if j < 6 else -M[j - 6, i]) for j in range(10)] for i in range(6)]
        + [list(M[i, j] for j in range(6)) + [B(0)] * 4 for i in range(4)]
    )
    return rhs, J, H


CENTER = (
    "-3.9255676063632587966449210486286554894412259144006220172710074241764441046",
    "-7.0594144768260911575561314138989029035004221743287809347458745776506977834",
    "-8.6405223055636037686249321079859580130659050573183514019390795133972237996",
    "-1.2468742247131485434082045695307239526631159838795018746808341413085608004",
    "-9.9622088284388528902599151633660686364296174041047942473479100510545057205",
    "14.2152053975338327316921842542560265474147252270419930516555742981324249641",
    "48.3320875254827127307697430776092188404901507018271028925102874752271081247",
    "1.51114081309768316808347883087882254028908211896042513014699992168798671228",
    "-13.177333876554167220568928086396292893179267382625313554570532841053530858",
    "40.4445974948046331683407750390257726501763954976910381061455594327125678628",
)


def norm_mat(A):
    return max(
        sum(abs(A[i, j]).abs_upper() for j in range(A.ncols())).abs_upper()
        for i in range(A.nrows())
    )


def main():
    radius = B("1e-43")
    degree = 116
    center = [B(t).mid() for t in CENTER]
    # Use a dyadic radius so the radius is a single positive point.
    radius = radius.mid()
    data, _ = calc(center, degree)
    f0, A0, _ = kkt(data, mv(center[6:]))
    box = [z + B(0, radius) for z in center]
    data, info = calc(box, degree)
    _, AB, H = kkt(data, mv(box[6:]))
    pre = A0.inv()
    I = Mat([[int(i == j) for j in range(10)] for i in range(10)])
    news = norm_mat(pre * f0)
    bound = norm_mat(I - pre * AB)
    print("Newton correction", news.str(7), "contraction", bound.str(7), flush=True)
    assert news < radius / 10 and bound < B("0.1")
    E, M, f, e = data
    # Chart with independent left log g, log p coordinates.
    D = Mat([[M[i, j] for j in range(2, 6)] for i in range(4)])
    assert abs(D.det()) > 0
    Dt = D.solve(Mat([[-M[i, j] for j in range(2)] for i in range(4)]))
    T = Mat(
        [[B(1), B(0)], [B(0), B(1)]] + [[Dt[i, j] for j in range(2)] for i in range(4)]
    )
    Hess = T.transpose() * H * T
    assert Hess[0, 0] < 0 and Hess.det() > 0
    al, ar, h, length, Kv, L, hj = info
    proj = Mat([[z.d[i, 0] for i in range(6)] for z in (L, hj)]) * T
    assert abs(proj.det()) > 0
    inv = proj.inv()
    original = inv.transpose() * Hess * inv
    assert original[0, 0] < 0 and original.det() > 0
    print(
        "K", box[4].exp().str(28), "g", box[0].exp().str(28), "P", box[1].exp().str(28)
    )
    print("ell", length.str(24), "h", h.str(24), "F", f.v.str(24))
    print("inward slopes on [-1,1]", al.str(24), ar.str(24))
    print(
        "K_v",
        Kv.str(12),
        "matching determinant",
        D.det().str(12),
        "projection determinant",
        proj.det().str(12),
    )
    print("Hessian in log(g),log(P)", Hess.str(12), "det", Hess.det().str(12))
    print(
        "Hessian in ell,h", original.str(12), "det", original.det().str(12), flush=True
    )
    assert certify(box[:5], al, ar) == 4
    print(
        "PASS strict local maximum of T - sqrt(2) A on order four, negative left sign."
    )


if __name__ == "__main__":
    main()
