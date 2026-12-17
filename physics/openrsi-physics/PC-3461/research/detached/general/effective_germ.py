"""Validated axis data and one fixed-K variation at x=1/64. See effective_germ.md."""

from fractions import Fraction
from flint import arb, ctx


class _Dual:
    __slots__ = ("v", "d")

    def __init__(self, v, d):
        self.v = v
        self.d = d

    def __add__(self, b):
        if isinstance(b, _Dual):
            return _Dual(self.v + b.v, self.d + b.d)
        return _Dual(self.v + b, self.d)

    __radd__ = __add__

    def __neg__(self):
        return _Dual(-self.v, -self.d)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, a):
        return (-self) + a

    def __mul__(self, b):
        if isinstance(b, _Dual):
            return _Dual(self.v * b.v, self.v * b.d + self.d * b.v)
        return _Dual(self.v * b, self.d * b)

    __rmul__ = __mul__

    def __truediv__(self, b):
        if isinstance(b, _Dual):
            v = self.v / b.v
            return _Dual(v, (self.d - v * b.d) / b.v)
        return _Dual(self.v / b, self.d / b)


def _prefix(a, degree, value_bound, derivative_bound):
    # Through degree+1 in the value and degree in the x derivative.
    v = a[degree + 1]
    f = (degree + 1) * v
    for n in range(degree, 0, -1):
        v = a[n] + v / 64
        f = n * a[n] + f / 64
    v = a[0] + v / 64

    def enclose(z, bound, order):
        radius = arb(bound) / (1 << order)
        return _Dual(z.v + arb(0, radius), z.d + arb(0, 448 * radius))

    return enclose(v, value_bound, degree + 1), enclose(f, derivative_bound, degree)


def _evaluate(a, degree, value_bound, derivative_bound):
    # Retain the tightest valid ball per quantity. Every fixed power of two
    # remains available at all subsequent degrees, even if higher terms wrap.
    v, f = _prefix(a, degree, value_bound, derivative_bound)
    order = 1
    while order < degree:
        w, h = _prefix(a, order, value_bound, derivative_bound)
        for old, new in ((v, w), (f, h)):
            if new.v.is_finite() and (
                not old.v.is_finite() or new.v.rad() < old.v.rad()
            ):
                old.v = new.v
            if new.d.is_finite() and (
                not old.d.is_finite() or new.d.rad() < old.d.rad()
            ):
                old.d = new.d
        order *= 2
    return v, f


def germ(g, P, D, i, j, degree):
    """Enclose (Rf,G,a,L,p) and their five derivatives at x=1/64.

    For the true jets assume 0<=g<=1, 0<=P<=11/4 and 0<=D<=4.
    Indices refer to (g,P,D). Differentiate by +jet_i and -jet_j.
    Return None if positivity or finite data could not be certified.
    The caller controls flint.ctx.prec. Inputs can be wider than the true jets.
    """
    if i == j or i not in range(3) or j not in range(3) or degree < 1:
        raise ValueError("Use two distinct jet indices from 0..2 and a positive degree")
    raw = (arb(g), arb(P), arb(D))
    if not all(v.is_finite() for v in raw):
        return None
    g, P, D = (_Dual(v, ((k == i) - (k == j)) * v) for k, v in enumerate(raw))
    u = 1 - g
    G = [g, P - 2 * g * u]
    q = [_Dual(arb(1), arb(0)), 3 * g - 1]  # Q/x
    Y = D - 2 * u * (P - g)
    W = []
    b = [
        g * P,
        2 * ((2 * g - 1) * g * P + g * D),
        P * D / 2 - 2 * u * g * D + (P + u * (1 - 4 * g)) * g * P,
    ]
    for n in range(degree):
        if n:
            Y = sum(G[k] * W[n - 1 - k] for k in range(n)) / n
        G.append(Y / ((n + 1) * (n + 2)))
        q.append(6 * G[n + 1] / ((n + 2) * (n + 3)))
        w = 10 * Y
        for k in range(1, n + 1):
            w += (n + 3 + 2 * k) * q[k] * W[n - k]
        W.append(-w / (n + 3))
        if n + 1 < degree:
            b.append(
                -sum(W[k] * b[n - k] for k in range(n + 1))
                / ((n + 1) * (n + 2) * (n + 3))
            )
    G, Gx = _evaluate(G, degree, 2, 6)
    Q, Qx = _evaluate([_Dual(arb(0), arb(0))] + q, degree, 1, 2)
    b, bx = _evaluate(b, degree, 5, 18)
    if not (G.v > 0 and Q.v > 0 and b.v > 0):
        return None
    root = (Q.v / 2).sqrt()
    C = _Dual(root, Q.d / (4 * root))
    a = C * Gx / G
    state = (Qx / (4 * C), G, a, b / (G * G), a + C * bx / b)
    result = tuple(z.v for z in state) + tuple(z.d for z in state)
    return result if all(v.is_finite() for v in result) else None


def margins():
    """Rational majorants for the complex axis germ."""
    F = Fraction
    r, h = F(1, 32), F(1, 64)
    g = 1 + h
    P, D = F(11, 4) + h, 4 + h
    gp = P + 2 * g * g
    assert D + 2 * g * (F(11, 4) + 2 * h) < 10
    assert gp * r + 10 * r * r < F(".2") and g + F(".2") < F("1.25")
    assert gp + 20 * r < 6
    assert 2 + 3 * h < F("2.05")
    assert r * (F("2.05") + 3 * F(".2")) < F(".1")
    assert r * F("1.1") < 1 and 1 + r * (2 * F("2.05") + 6 * F(".2")) < 2
    lo, hi = F(".9"), F("1.1")
    assert F(10, 3) * hi**2 * 20 / lo**3 < 112
    assert 10 + r * F("1.25") * 112 < 20
    dg = r * r / 2
    dq = 3 * r * dg
    dw = F(10, 3) * ((hi**2 + 40 * hi * dq) / lo**3 + 60 * hi**2 * dq / lo**4)
    assert dw < 6 and r * (112 * dg + F("1.25") * 6) < F(1, 4)
    b0 = g * P
    b1 = 2 * ((1 + 2 * h) * g * P + g * D)
    b2 = P * D / 2 + 2 * g * g * D + (P + g * (3 + 4 * h)) * g * P
    assert b0 < 3 and b1 < 15 and b2 < 32
    assert 3 + 15 * r + 32 * r * r + 112 * 5 * r**3 / 6 < 5
    assert 15 + 64 * r + 112 * 5 * r**2 / 2 < 18
    assert 112 * r**3 / 6 < 1
    assert (F(11, 4) + 4) / h < 448
    # Normalized lower bounds for two positive jets.
    assert 1 - 2 * h - 3 * h * h > F(1, 2)
    assert 1 + 2 * h + 6 * h * h < 2
    assert 2 + 3 * 112 * h**3 / 6 < 3
    assert F(1, 2) - 3 * 112 * h**3 / 6 > F(".49")
    assert 4 * h / hi > F(1, 100) and 4 * h / lo < 1
    assert F(".49") * h * 2**49 > 2**41
    assert F(".49") * h**2 * 2**96 > 2**82
    assert lo * h > F(1, 128)
    assert 448 * 18 < 2**13 and 448 * 4 < 2**13
    # Each term in a state or tangent expression has denominator
    # at worst b^3, G^3 or C^2 up to integer factors in the numerator.
    assert 6 * 2**13 * 2 * 18 * 2**288 < 2**320


def _affine():
    # The (0,2) variation at (1/4,5/8,9/16) preserves G''(0)=0 to first order.
    x = arb(1) / 64
    G, dG = (1 + x) / 4, (1 - x) / 4
    Q, dQ = x - x * x / 4 + x**3 / 4, (3 * x * x - x**3) / 4
    Qx, dQx = 1 - x / 2 + 3 * x * x / 4, (6 * x - 3 * x * x) / 4
    b, db = arb(5) / 32 + x / 8 + x * x / 16, arb(5) / 32 - x * x / 8
    bx, dbx = (1 + x) / 8, -x / 4
    C = (Q / 2).sqrt()
    t = dQ / (2 * Q)
    R, a, L = Qx / (4 * C), C / (4 * G), b / (G * G)
    p = a + C * bx / b
    dR, da, dL = dQx / (4 * C) - t * R, a * (t - 1 - dG / G), L * (db / b - 2 * dG / G)
    dp = da + C * (dbx + bx * (t - db / b)) / b
    return R, G, a, L, p, dR, dG, da, dL, dp


def _test():
    if not __debug__:
        raise RuntimeError("Use assertions")
    margins()
    for n in (16, 32, 64, 128):
        prec = ctx.prec
        try:
            ctx.prec = 4 * n + 80
            jets = arb(1) / 4, arb(5) / 8, arb(9) / 16
            exact = _affine()
            vals = germ(*jets, 0, 2, n)
            assert vals and all(v.contains(e) for v, e in zip(vals, exact))
            assert max(v.rad() for v in vals) < arb(1 << 20) / (1 << n)
            # Nonconstant data and the homogeneous solution.
            for jets in [
                (arb(1) / 5, arb(2) / 5, arb(1) / 8),
                (arb(3) / 8, arb(15) / 32, arb(15) / 128),
            ]:
                vals = [germ(*jets, i, (i + 1) % 3, n) for i in range(3)]
                assert all(vals)
                for k in range(5, 10):
                    assert sum(v[k] for v in vals).contains(0)
                if jets[0] == arb(3) / 8:
                    assert vals[0][2].contains(0) and vals[0][4].contains(0)
                wide = tuple(v + arb(0, arb(1) / 1024) for v in jets)
                box = germ(*wide, 0, 1, n)
                assert box and all(c.contains(v.mid()) for c, v in zip(box, vals[0]))
            if n == 128:
                for k in range(3):
                    jets = [arb((1, -41))] * 3
                    jets[k] = arb(0)
                    assert germ(*jets, (k + 1) % 3, k, n)
            assert germ(arb(0), arb(0), arb(0), 0, 1, n) is None
            print("PASS degree", n, "precision", ctx.prec)
        finally:
            ctx.prec = prec


if __name__ == "__main__":
    _test()
