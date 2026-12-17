"""Rational positive-end curvature bounds. See finite_tail.md."""

from fractions import Fraction as Q
from dataclasses import dataclass


def _inverse(a):
    """Check inverse positivity for the four simultaneous majorants."""
    n = len(a)
    eye = [[Q(i == j) for j in range(n)] for i in range(n)]
    M = [[x - y for x, y in zip(row, arow)] + row for row, arow in zip(eye, a)]
    for i in range(n):
        if M[i][i] <= 0:
            raise _NoContraction("Majorant matrix does not contract")
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(n):
            if j != i:
                M[j] = [x - M[j][i] * y for x, y in zip(M[j], M[i])]
    ans = tuple(tuple(row[n:]) for row in M)
    if any(x < 0 for row in a for x in row) or any(x < 0 for row in ans for x in row):
        raise ValueError("Majorant sign error")
    return ans


def _dot(x, y):
    return sum(a * b for a, b in zip(x, y))


# Bounds on normalized third partials D_UUU/z,...,D_EEE/z.
A, B, C, D = map(Q, (".81", ".97", "5.1", "72"))
# Absolute components divided by S.
I, J = Q("1.054"), Q(".75")
c, f = Q(".71"), Q("2.4")


@dataclass(frozen=True)
class Estimate:
    beta: Q
    inverse: tuple
    angular: tuple
    r: Q
    d: Q
    z: Q
    F: Q
    W: Q
    alpha: Q
    uu: Q
    ue: Q
    ee: Q

    def _first(self, Y, N, L):
        y, n, l = map(Q, (Y, N, L))
        if min(y, n, l) < 0:
            raise ValueError("Need upper bounds on absolute values")
        source = (0, 0, y, n)
        rhs = [b + a * l for b, a in zip(source, self.angular)]
        return tuple(_dot(row, rhs) for row in self.inverse)

    def linear(self, Y, N, L):
        """Linear graph bound from |R_1|, S(E_1,Z_1), |lambda_1|."""
        return self._first(Y, N, L)[0]

    def quadratic(self, Y, N, L, second):
        """Additional Hessian bound from |R_1|, S(E_1,Z_1), |lambda_1|."""
        p, x, y, n = self._first(Y, N, L)
        e, w = J * n, I * n
        angular = self.W * Q(L) * (c * x + f * e)
        fp = 2 * y * p + 6 * w * w
        fx = (
            2 * y * p
            + 3 * w * w
            + (self.uu * x * x + 2 * self.ue * x * e + self.ee * e * e) / 2
            + self.z * angular
        )
        fy = (
            2 * y * y
            + self.z * (A * x * x + 2 * B * x * e + C * e * e) / 2
            + self.z**2 * c * angular
        )
        fn = (
            2 * y * w
            + self.d * (B * x * x + 2 * C * x * e + D * e * e) / 6
            + self.d * self.z * f * angular / 3
        )
        return _dot(
            second.inverse[0],
            (
                fp / (self.r - second.beta),
                fx / self.F,
                fy / (2 * self.r + second.beta),
                fn / (self.alpha + second.beta),
            ),
        )


def _estimate(h, dmax, r, R, beta):
    """For a stable cut with M <= .30, S <= h, d <= dmax, r <= R_cut <= R.

    Assumes actual stable data, with 0<d<sqrt(1/2). Inputs are upper/lower
    bounds as indicated. Use integers, fractions or decimal strings.
    """
    h, d, r, R = map(Q, (h, dmax, r, R))
    if not (
        0 <= h <= Q(".10")
        and 0 < d <= Q(".708")
        and Q(".80") <= r <= 1 <= R <= Q("1.25")
    ):
        raise ValueError("Parameters outside the checked domain")
    z = min(Q(".5"), d * d)
    O = Q("1.414")
    M = Q("3.2") * h * h
    p = Q("2.9") * h * h
    e = J * h
    t = z * (A * M * M + 2 * B * M * e + C * e * e) / 4
    F = 1 - M / 2 - t
    G = 1 + t
    if F <= r * r or G >= R * R:
        raise ValueError("Need a wider radial corridor")
    W = 1 / (1 - z * (c * M + f * e))
    uu = 1 + z * (A * M + B * e)
    ue = z * (B * M + C * e)
    ee = 20 + z * (C * M + D * e)
    b1 = d * (B * M + C * e) / 6
    b2 = d * (C * M + D * e) / 6
    a0 = r / 2 - d * max(G - r * r, 1 - F) / (4 * (O - d / 2))
    a1 = Q(1, 2) - d * max(R * R - F, G - 1) / (4 * (O - d * R / 2))
    a = min(a0, a1)
    alpha = a - b2 * J / 2
    angular_drift = d * (B * M * M + 2 * C * M * e + D * e * e) / 12
    if alpha <= 0 or (h and angular_drift >= a * h):
        raise ValueError("Oscillator estimate failed")
    coupl = (
        3 * h / (1 - d * R / (2 * O))
        + z * J * (B * M * M + 2 * C * M * e + D * e * e) / 4
    )
    sigma = a - angular_drift / h if h else a
    mat = [
        [0, 0, p / (r + 2 * sigma - beta), 6 * I * I * h / (r + sigma - beta)],
        [R / F, 0, p / F, coupl / F],
        [0, uu / (4 * r + 2 * beta), 0, ue * J / (4 * r + 2 * beta)],
        [0, b1 / (alpha + beta), I * h / (alpha + beta), 0],
    ]
    angular = (
        0,
        W / (2 * F),
        z * c * W / (4 * r + 2 * beta),
        d * f * W / (6 * (alpha + beta)),
    )
    return Estimate(beta, _inverse(mat), angular, r, d, z, F, W, alpha, uu, ue, ee)


@dataclass(frozen=True)
class Budget:
    gradients: tuple
    hessians: tuple

    def linear(self, Y, N, L):
        """Absolute first-order stable p graph bound for |R_1|, S(E_1,Z_1), |lambda_1|."""
        args = tuple(map(Q, (Y, N, L)))
        if min(args) < 0:
            raise ValueError("Need nonnegative upper bounds")
        return _dot(self.gradients, args)

    def quadratic(self, Y, N, L):
        """Additional absolute Hessian bound for the same direction."""
        args = tuple(map(Q, (Y, N, L)))
        if min(args) < 0:
            raise ValueError("Need nonnegative upper bounds")
        y, n, l = args
        terms = (y * y, n * n, l * l, y * n, y * l, n * l)
        return min(_dot(q, terms) for q in self.hessians)


class _NoContraction(ValueError):
    pass


def _up(x):
    return Q(-((-x * 10**12).__floor__()), 10**12)


def budget(h, dmax=".708", r=".8", R="1.25"):
    """For stable canonical cuts with M <= .30, S <= h, d <= dmax, r <= R_cut <= R.

    Assumes actual stable data, with 0<d<sqrt(1/2). Use fractions or decimal strings
    to preserve exact rational inputs. For data from multiple cuts use one budget
    with upper h,dmax,R and lower r valid for every cut of interest.
    """
    basis = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    cross = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
    gradients, hessians = [], []
    for i in (0, 2, 3, 4, 5, 6):
        beta = Q(i, 20)
        try:
            b = _estimate(h, dmax, r, R, beta)
            t = _estimate(h, dmax, r, R, 2 * beta) if i else b
        except _NoContraction:
            continue
        for graph in (b, t):
            gradients.append([graph.linear(*v) for v in basis])
        diag = [b.quadratic(*v, t) for v in basis]
        off = [b.quadratic(*v, t) - _dot(v, diag) for v in cross]
        hessians.append(tuple(_up(a) for a in diag + off))
    if not hessians:
        raise ValueError("The majorant did not contract")
    return Budget(tuple(_up(min(x)) for x in zip(*gradients)), tuple(hessians))


class Int:
    def __init__(self, a, b=None):
        self.lo = Q(a)
        self.hi = Q(a if b is None else b)
        assert self.lo <= self.hi

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def __add__(self, b):
        b = interval(b)
        return Int(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Int(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + -b

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        b = interval(b)
        products = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return Int(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = interval(b)
        assert b.lo > 0
        return self * Int(1 / b.hi, 1 / b.lo)

    def __pow__(self, i):
        v = Int(1)
        for _ in range(i):
            v = v * self
        return v

    def exp(self):
        assert self.hi < 1
        return Int(1 + self.lo, 1 / (1 - self.hi))


def interval(x):
    return x if isinstance(x, Int) else Int(x)


def _coeff(bins=128, Umin="-.30"):
    V = [0] * 4
    for j in range(bins):
        z = Int(Q(j, 2 * bins), Q(j + 1, 2 * bins))
        m = (1 + z) / 3
        a = 3 * m / (4 - 2 * m)
        b = a * a / 6 + Q(1, 8)
        rho = Q(1, 2) - a / 3
        C = [c + 2 * b for c in (rho, 1 - 3 * rho, 3 * rho - 2, 0)]
        F = [f - 2 * a for f in (1, -3, 3, 0)]
        v = (6 * m, 2 - 2 * m, 2 - 4 * m, -4)
        U, E = Int(Umin, 0), Int("-.075", ".075")
        assert C[2].mag() <= Q(".71") and F[2].mag() <= Q("2.4")
        P = [(c, f, t * (z * (c * U + f * E)).exp()) for c, f, t in zip(C, F, v)]
        for i in range(4):
            s = sum(t * c ** (3 - i) * f**i for c, f, t in P)
            V[i] = max(V[i], s.mag())
    return V


def _center():
    import sympy as sp

    m = sp.symbols("m")
    a = 3 * m / (4 - 2 * m)
    b = a * a / 6 + sp.Rational(1, 8)
    rho = sp.Rational(1, 2) - a / 3
    u = [s + 2 * b for s in (rho, 1 - 3 * rho, 3 * rho - 2, 0)]
    e = [s - 2 * a for s in (1, -3, 3, 0)]
    w = (6 * m, 2 - 2 * m, 2 - 4 * m, -4)
    z = 3 * m - 1
    for i, j, target in [
        (0, 0, 0),
        (1, 0, 2 * z),
        (0, 1, 0),
        (2, 0, 6 * m * (1 - m) / (2 - m)),
        (1, 1, 0),
        (0, 2, 6 * (6 - 8 * m)),
    ]:
        raw = sum(v * x**i * y**j for v, x, y in zip(w, u, e))
        assert sp.cancel(raw - target) == 0


def verify():
    _center()
    coeff = _coeff()
    assert all(x < b for x, b in zip(coeff, (A, B, C, D)))
    print("PASS center and third partials", tuple(float(s) for s in coeff))
    O, d = Q("1.414"), Q(".708")
    eta = d * Q("1.25") / (2 * O)
    assert O**2 < 2 and d**2 > Q(".5")
    assert I * I * (1 - eta**2) > 1 and J * J * O * O * (1 - eta**2) > 1
    h = Q(".10")
    U, E = Q(".30"), J * h
    F = 1 - U / 2 - (A * U**2 + 2 * B * U * E + C * E**2) / 8
    V = 3 / (1 - eta) + D * J**3 * h / 12
    assert F > Q(".83")
    assert V / (2 * F) < Q("3.2") and V / Q("1.6") < Q("2.9")
    assert c * U + f * E < 1
    print("PASS constraint, volume and pressure")
    for h, g, q in [
        (".01", (".002", ".06", ".038"), (".2", "3.1", "2.9")),
        (".025", (".012", ".159", ".111"), (".46", "3.75", "3.1")),
        (".05", (".059", ".377", ".302"), ("1.13", "4.92", "4.58")),
        (".075", (".184", ".813", ".68"), ("2.44", "7.5", "7.8")),
        (".1", (".559", "1.924", "1.679"), ("6.6", "16.3", "18.6")),
    ]:
        b = budget(h)
        assert all(x < y for x, y in zip(b.gradients, map(Q, g)))
        y, n, l = map(Q, q)
        upper = (y * y, n * n, l * l, 2 * y * n, 2 * y * l, 2 * n * l)
        assert any(all(0 <= x < z for x, z in zip(row, upper)) for row in b.hessians)
        v = (1, 2, 3)
        assert b.quadratic(*v) < _dot(v, tuple(map(Q, q))) ** 2
        assert b.linear(*v) < _dot(v, tuple(map(Q, g)))
        print("PASS h", h, "gradient", g, "squared Hessian bound", q)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
