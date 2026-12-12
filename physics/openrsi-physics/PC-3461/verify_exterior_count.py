"""Rational certificate for the exterior order theorem. All enclosures are
in units of 1/D except for intermediate products with explicit divisors.
Run without -O.
"""

from fractions import Fraction as F
from math import isqrt, lcm

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate")

D = 1 << 224
DEG = 49
I = range(4)
ZERO = (0, 0, 0, 0)
BASE = (2 * D, -3 * D // 2, 2 * D, -2 * D)


def up(x, d=D):
    return -(-x // d)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


class Ball:
    """Real enclosure (x+[-e,e])/D."""

    def __init__(self, x, e=0):
        self.x = x
        self.e = e

    def __neg__(self):
        return Ball(-self.x, self.e)

    def __add__(self, y):
        return Ball(self.x + y.x, self.e + y.e)

    def __sub__(self, y):
        return Ball(self.x - y.x, self.e + y.e)

    def __rmul__(self, n):
        return Ball(n * self.x, abs(n) * self.e)

    def __mul__(self, y):
        return Ball(self.x * y.x // D, 1 + up(abs(self.x) * y.e + self.e * y.mag()))

    def __truediv__(self, y):
        assert y.x > y.e
        r = Ball(D * D // y.x, 1 + up(D * D * y.e, y.x * (y.x - y.e)))
        return self * r

    def mag(self):
        return abs(self.x) + self.e


def quad(x, y):
    """12 times the bilinear part."""
    b, v, c, z = x
    B, V, C, Z = y
    return (
        12 * (b * (B + V)),
        8 * (v * V) - 3 * (c * C) - 6 * (c * V) - 18 * (b * C),
        -12 * (b * C),
        12 * (z * (B + V + C) + b * C),
    )


def linear(x):
    b, v, c, z = x
    return (-6 * b, -12 * v + 3 * c - 12 * z, -24 * z, -6 * z)


def prepare():
    r = isqrt(5 * D * D) - D
    lam = Ball(r, 1)
    one = Ball(D)
    zero = (Ball(0),) * 4
    C = {
        (1, 0): (Ball(-D // 8), Ball((2 * D - r) // 16, 2), Ball(0), Ball(D // 8)),
        (0, 1): (Ball(D // 64), Ball(0), Ball(-D // 32), Ball(3 * D // 64)),
    }
    for k in range(2, DEG + 1):
        for i in range(k + 1):
            j = k - i
            rhs = zero
            for a in range(i + 1):
                for d in range(j + 1):
                    if 0 < a + d < k:
                        rhs = plus(rhs, quad(C[a, d], C[i - a, j - d]))
            # Solve (qI-M) X = rhs/12.
            q = i * lam + (2 * j) * one
            e, w, m, n = tuple(x / (12 * one) for x in rhs)
            # Add rows 1 and 4, then solve row 3.
            total = (e + n) / (q - 2 * one)
            c = (m - 2 * total) / (q + 2 * one)
            b = (2 * w + (q + 4 * one) * e - 6 * c - 2 * total) / (q * q + 2 * q - 4 * one)
            v = ((q - 2 * one) * b - e) / (2 * one)
            C[i, j] = b, v, c, total - b
    mass = [0] + [
        sum(max(v.mag() for v in C[i, k - i]) for i in range(k + 1)) for k in range(1, DEG + 1)
    ]
    t = up(D, 10**47)
    loss = sum(m * sum(mass[DEG + 1 - i :]) for i, m in enumerate(mass))
    # max norms of M and Q are at most 11 and 4.
    assert (DEG + 1) * r > 60 * D
    assert 4 * (loss + 2 * t * sum(mass) + t * t) < 49 * D * t
    assert 8 * (sum(mass) + t) < 49 * D
    # Uniform bound to the left of y=0 used in the order-zero check.
    for u, a in [(0, 13), (1, 4)]:
        assert 1000 * (sum(C[i, j][u].mag() for i, j in C if i + j > 1) + t) < a * D
    poly = []
    for j in range(DEG + 1):
        row = zero
        for i in range(DEG + 1 - j):
            if i + j:
                row = plus(row, C[i, j])
        poly.append(row)
    rem = tuple(sum(up(x.mag() * i * (i - 1), 2) for i, x in enumerate(col)) for col in zip(*poly))
    return poly, rem, t


def initial(data, center, radius):
    """Affine model in |zeta| <= 2, mu = (center + radius*zeta)/D."""
    poly, rem, t = data
    assert 0 <= center and 64 * (center + 2 * radius) <= D
    u = Ball(64 * center)
    w = Ball(64 * radius)
    x = y = (Ball(0),) * 4
    for row in reversed(poly):
        y = plus(x, tuple(v * u for v in y))
        x = plus(row, tuple(v * u for v in x))
    y = tuple(v * w for v in y)
    err = tuple(
        a.e + 2 * b.e + t + up(m * (128 * radius) ** 2, D * D) for a, b, m in zip(x, y, rem)
    )
    return plus(BASE, tuple(v.x for v in x)), tuple(v.x for v in y), err


def trial(a, d, S, m):
    """Polynomial pair for one normalized step. The returned defect omits
    the quadratic remainder (handled separately by nonlinear comparison)."""
    A = [a]
    B = [d]
    for k in range(m):
        b, v, c, z = linear(A[k])
        p, u, r, t = linear(B[k])
        b, v, c, z = b * D, v * D, c * D, z * D
        p, u, r, t = p * D, u * D, r * D, t * D
        for j in range(k + 1):
            x, y, w, h = A[j]
            X, Y, W, H = B[j]
            e, f, g, l = A[k - j]
            R = x * g
            U = X * g + e * W
            b += 12 * x * (e + f)
            v += y * (8 * f - 6 * g) - 3 * w * g - 18 * R
            c -= 12 * R
            z += 12 * (h * (e + f + g) + R)
            p += 12 * (X * (2 * e + f) + Y * e)
            u += Y * (16 * f - 6 * g) - 6 * W * (g + f) - 18 * U
            r -= 12 * U
            t += 12 * (H * (e + f + g) + (X + Y + W) * l + U)
        w = 12 * D * S * (k + 1)
        A.append((b // w, v // w, c // w, z // w))
        B.append((p // w, u // w, r // w, t // w))
    x = [max(map(abs, row)) for row in A]
    y = [max(map(abs, row)) for row in B]
    # l_infinity norms: linear <= 9/4, bilinear <= 4.
    tail = 3 * D * (x[m] + 2 * y[m])
    s = 0
    for j in range(m + 1):
        s += x[m - j]
        tail += 4 * s * (x[j] + 4 * y[j])
    err = up(tail, D * S) + 3 * m * (m + 1) // 2
    return tuple(map(sum, zip(*A))), tuple(map(sum, zip(*B))), err, A, B


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def inverse(T):
    A = [list(map(F, row)) + [F(i == j) for j in I] for i, row in enumerate(T)]
    for i in I:
        j = next(j for j in range(i, 4) if A[j][i])
        A[i], A[j] = A[j], A[i]
        A[i] = [v / A[i][i] for v in A[i]]
        for j in I:
            if i != j:
                A[j] = [a - A[j][i] * b for a, b in zip(A[j], A[i])]
    return tuple(tuple(row[4:]) for row in A)


def scaled(rows):
    k = lcm(*(x.denominator for row in rows for x in row))
    return k, tuple(tuple(int(x * k) for x in row) for row in rows)


def mapbox(T, x):
    k, L = T
    return tuple(up(dot(map(abs, row), x), k) for row in L)


class Basis:
    """Linear enclosure coordinates. A final pair may use a common Euclidean bound."""

    def __init__(self, T, pair=False):
        self.pair = pair
        P = inverse(T)
        self.T = scaled(T)
        self.U = scaled(P)
        self.defect = tuple(sum(map(abs, row)) for row in self.T[1])
        col = list(zip(*P))
        # Jacobian of T F(T^-1 w) is affine in w.
        jac = []
        for row in T:
            for a in col:
                v = [dot(row, linear(a))]
                v += [dot(row, plus(quad(a, b), quad(b, a))) for b in col]
                jac.append(tuple(x / 12 for x in v))
        self.jac = scaled(jac)
        den, rows = self.jac
        self.nonlinear = tuple(
            tuple(
                (j, k, abs(rows[4 * i + j][k + 1])) for j in I for k in I if rows[4 * i + j][k + 1]
            )
            for i in I
        )
        # Optional internal check on the scaled coefficients.
        for i in I:
            for j in I:
                for k in I:
                    assert rows[4 * i + j][k + 1] == rows[4 * i + k][j + 1]

    def boxes(self, A):
        # Twice the midpoint and twice the radius, times T's common denominator.
        _, R = self.T
        a, b, c, d = A[0]
        mid, rad = [], []
        for p, q, r, t in R:
            values = [x * p + y * q + w * r + h * t for x, y, w, h in A[1:]]
            mid.append(2 * (a * p + b * q + c * r + d * t) + sum(values))
            rad.append(sum(map(abs, values)))
        return mid, rad

    def size(self, B):
        k, R = self.T
        return tuple(
            up(2 * sum(abs(x * p + y * q + w * r + h * t) for x, y, w, h in B), k)
            for p, q, r, t in R
        )

    def matrix(self, A, S):
        base, rad = self.boxes(A)
        den, rows = self.jac
        g = 2 * self.T[0]
        scale = g * den * S
        v = tuple(
            (
                k * g * D + a * base[0] + b * base[1] + c * base[2] + d * base[3],
                abs(a) * rad[0] + abs(b) * rad[1] + abs(c) * rad[2] + abs(d) * rad[3],
            )
            for k, a, b, c, d in rows
        )
        m = [
            [
                up((x if i == j else abs(x)) + r, scale)
                for j, (x, r) in enumerate(v[4 * i : 4 * i + 4])
            ]
            for i in I
        ]
        if self.pair:
            # Upper bound on lambda_max of the Hermitian part of the 2x2 block.
            ab = abs(v[11][0] + v[14][0]) + v[11][1] + v[14][1]
            rate = max(m[2][2], m[3][3]) + up(ab, 2 * scale)
            m[2][2] = m[3][3] = rate
            m[2][3] = m[3][2] = 0
        return m


AX = Basis(((1, 0, 0, 1), (-27, -18, 17, 20), (1, 0, 2, 1), (27, 18, 43, 20)))
EQ = Basis(((6, 2, -1, 0), (0, 1, 0, 1), (0, 0, 4, 0), (0, 0, 1, 8)), True)
CAP = Basis(((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)))


def hypot(x, y):
    return 1 + isqrt(x * x + y * y)


def bound(R, A, B, old, defect, S, base=False):
    size = R.size(B)
    eps = tuple(up(k * defect, R.T[0]) for k in R.defect)
    m = R.matrix(A, S)
    exp, phi = [], []
    for i in I:
        d = m[i][i]
        if abs(d) > D:
            return None
        m[i][i] = 0
        # degree 4 Taylor + uniform absolute order 5 remainder
        exp.append(
            D
            + d
            + up(d * d * (60 * D**3 + 20 * d * D**2 + 5 * d * d * D + 2 * abs(d) ** 3), 120 * D**4)
        )
        phi.append(D + up(d, 2) + up(d * d, 4 * D))
    g = 2 * D * S * R.jac[0]
    sup = old
    for _ in range(17):
        if max(sup) > 15 * D:
            return None
        s = plus(sup, size)
        f = [
            eps[i] + up(dot(m[i], sup)) + up(sum(k * s[a] * s[b] for a, b, k in R.nonlinear[i]), g)
            for i in I
        ]
        if R.pair:
            f[2] = f[3] = hypot(f[2], f[3])
        new = tuple(up(exp[i] * old[i] + phi[i] * f[i]) for i in I)
        if all(max(old[i], new[i]) < sup[i] for i in I):
            if base:
                assert all(row == ZERO for row in B)
                negative_W(A, adapt(R, CAP, sup))
            # A real enclosure of the integral of b over this step.
            # The interval |zeta| <= 2 also covers any restricted subdisk.
            err = adapt(R, CAP, sup)[0]
            lower = sum((a[0] - 2 * abs(d[0])) // (i + 1) for i, (a, d) in enumerate(zip(A, B)))
            upper = sum(up(a[0] + 2 * abs(d[0]), i + 1) for i, (a, d) in enumerate(zip(A, B)))
            return new, (lower - err) // S, up(upper + err, S)
        sup = tuple(max(old[i], new[i]) * 33 // 32 + 1 for i in I)
    return None


def adapt(R, T, x):
    if R == T:
        return x
    a = mapbox(T.T, mapbox(R.U, x))
    if T.pair:
        h = hypot(*a[2:])
        return a[:2] + (h, h)
    return a


CENTER = 145182266094931480450125395599677187166394803083571990267724654133


def negative_W(A, radii):
    data = []
    for col, err in zip(zip(*A), radii):
        x = col[0] + sum(min(v, 0) for v in col[1:]) - err
        y = col[0] + sum(max(v, 0) for v in col[1:]) + err
        data.append(Ball((x + y) // 2, up(y - x, 2)))
    b, v, c, z = data
    # -36*(b*x)^3 W
    result = (
        b * (30 * (c * c) + 24 * c + 48 * z)
        + v * (10 * (c * c) + 20 * c + 16 * z)
        + 3 * (c * c * c)
        + 3 * (c * c)
        + 12 * (c * z)
        - 6 * c
        + 24 * z
    )
    assert result.x > result.e


def entrance(a, d, e):
    b, v, c, z = a
    p, u, w, l = d
    # Derivatives use parameter scale WIDTH/D on the wider, overlapping bracket.
    assert 48 * D < (p - e[0]) * 10**6 and 10 * (p + e[0]) * 10**6 < 512 * D
    assert 10**7 * (abs(b - D // 2) + e[0]) < D
    assert abs(v) + abs(u) + e[1] < D // (5 * 10**12)
    assert 9 * D < 10**13 * (c - abs(w) - e[2]) and 10**12 * (c + abs(w) + e[2]) < D
    assert abs(z) + abs(l) + e[3] < D // (5 * 10**12)
    assert max(abs(d[i]) + e[i] for i in (1, 2, 3)) * 10**18 < 64 * D


def terminal(a, d, e):
    b, v, c, z = [abs(x) + 2 * abs(y) + r for x, y, r in zip(a, d, e)]
    if b * 4000 > D or z * 4000 > D or v * 12 > D:
        return None
    C = up((c + 10 * z) * D, D - 28 * b)
    if 50 * C >= 9 * D:
        return None
    error = e[2] + 10 * z + up(28 * b * C)
    if abs(a[2]) > abs(d[2]) + error:
        return "excluded"
    if abs(d[2]) > error and abs(a[3]) > abs(d[3]) + e[3] and d[2] * a[3] < 0:
        return "oriented"
    return None


def evolve(data, center, radius, start, stop, S, m, mode, state=None):
    if state is None:
        x, d, e = initial(data, center, radius)
        R = CAP
        lower = upper = 0
        assert start == 0
    else:
        R, x, d, e, lower, upper = state
    for j in range(start * S, stop * S):
        basis = (
            AX
            if j < 2 * S
            else (EQ if j >= 4 * S and x[0] * 6 >= D and 10000 * center >= 44 * D else CAP)
        )
        e = adapt(R, basis, e)
        R = basis
        if mode == "low":
            b, v, c, z = x
            err = adapt(R, CAP, e)
            if 12 * b + v + abs(12 * d[0] + d[1]) + 12 * err[0] + err[1] < 0:
                return "discarded"
        if mode == "finite" and x[0] * 4000 <= D:
            test = terminal(x, d, adapt(R, CAP, e))
            if test == "oriented":
                return (1 if d[2] > 0 else -1, lower, upper + up(D, 1000))
            if test:
                return test
        a, p, de, A, B = trial(x, d, S, m)
        new = bound(R, A, B, e, de, S, mode == "base")
        if new is None:
            return None
        e, lo, hi = new
        lower += lo
        upper += hi
        x, d = a, p
    if mode == "base":
        err = adapt(R, CAP, e)
        assert terminal(x, d, err) == "excluded"
        assert 100 * (abs(10 * x[2] + D) + 10 * err[2]) < 3 * D
        return True
    if mode == "entry":
        entrance(x, d, adapt(R, CAP, e))
        return lower, upper
    if mode == "prefix":
        return R, x, d, e, lower, upper
    return None


WIDTH = D // 10**31
LOW = (27 * D) // 10000


def narrow(result, center, radius, x, w):
    """Restriction of the affine model to a smaller parameter disk."""
    R, a, d, e, lower, upper = result
    assert abs(x - center) + 2 * w <= 2 * radius
    y = plus(a, tuple(v * (x - center) // radius for v in d))
    p = tuple(v * w // radius for v in d)
    return R, y, p, plus(e, adapt(CAP, R, (3,) * 4)), lower, upper


def part(data, lo, hi, mode="finite"):
    power = D.bit_length() - (CENTER - hi).bit_length()
    start = max(0, (137 * power) // 100 - 55)
    stop = 17 if mode == "low" else 42 + (14 * power) // 10
    c = (hi + lo) // 2
    w = hi - c
    prefix = None
    if start:
        prefix = evolve(data, c, w, 0, start, 6, 38, "prefix")
        assert prefix
    m = 14 if mode == "low" else min(28, 14 + power // 3)
    S = 8 if power <= 12 else 6

    def test(a, b, depth=0):
        x = (a + b) // 2
        r = b - x
        assert depth < 22 and r > 0, (a, b, depth, power)
        state = None if prefix is None else narrow(prefix, c, w, x, r)
        ans = evolve(data, x, r, start, stop, S, m, mode, state)
        if ans:
            return 1, ([(a, b, *ans)] if isinstance(ans, tuple) else []), depth
        l, u, i = test(a, x, depth + 1)
        k, v, j = test(x, b, depth + 1)
        return l + k, u + v, max(i, j)

    return test(lo, hi)


def tasks():
    for i in range(16):
        yield LOW * i // 16, LOW * (i + 1) // 16, "low"
    distance = WIDTH
    while CENTER - distance > LOW:
        lo = max(LOW, CENTER - 2 * distance)
        hi = CENTER - distance
        yield lo, hi, "finite"
        distance *= 2


def certify(workers):
    from concurrent.futures import ProcessPoolExecutor

    data = prepare()
    print("PASS unstable series remainder and incoming bounds", flush=True)
    assert 0 < LOW < CENTER - WIDTH < CENTER + WIDTH < D // 64
    assert evolve(data, LOW, 0, 0, 20, 128, 10, "base")
    print("PASS order-zero reference trajectory and terminal sign", flush=True)
    bracket = evolve(data, CENTER, 16 * WIDTH, 0, 112, 6, 38, "entry")
    assert bracket and 100 * (bracket[1] - bracket[0]) < D
    print("PASS connection bracket, position and derivatives", flush=True)
    intervals = list(tasks())
    end = 0
    for left, right, mode in sorted(intervals):
        assert left == end < right
        assert (mode == "low" and right <= LOW) or (mode == "finite" and left >= LOW)
        end = right
    assert end == CENTER - WIDTH
    with ProcessPoolExecutor(max_workers=workers) as pool:
        pending = [
            (mode, pool.submit(part, data, left, right, mode))
            for left, right, mode in reversed(intervals)
        ]
        low = excluded = depth = 0
        cells = []
        for i, (mode, job) in enumerate(pending, 1):
            n, r, j = job.result()
            if mode == "low":
                low += n
            else:
                excluded += n - len(r)
                cells.extend(r)
            depth = max(depth, j)
            if i % 20 == 0:
                print("Checked", i, "of", len(pending), "initial parameter intervals", flush=True)
    print(
        "PASS all finite parameters:",
        low,
        "low exclusions,",
        excluded,
        "terminal exclusions,",
        len(cells),
        "oriented. Maximum bisection depth",
        depth,
    )

    # Compare log slopes at successive roots. The cut variable is
    # integral b dy from 0, including a bound on the remaining tail.
    cells.sort()
    for i, (a, b, sign, x, y) in enumerate(cells):
        assert x <= y
        for c, d, other, u, v in cells[i + 1 :]:
            assert b <= c
            if sign != other:
                assert 100 * (u - y) > 95 * D, (i, a, b, c, d, u - y)
        if a < CENTER - 16 * WIDTH:
            assert 4 * (y - bracket[0]) < 43 * D, (i, a, b, y - bracket[0])
    print("PASS separation of exterior slopes and overlap with the analytic tail")


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8, help="number of worker processes")
    certify(parser.parse_args().jobs)
